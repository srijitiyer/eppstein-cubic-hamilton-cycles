import EppsteinClosureDefs

/-!
# The excess gluing checks: computable definitions (Milestone 8)

The excess case of Part E (`proof.md` E6, and the `n = 20` check of §"Base cases") is one Boolean
function, `XS.excessCheck`, run by `native_decide` in the closure files `EppsteinClosureE6*` and
`EppsteinClosureN20`. This file only defines it; `EppsteinExcessSound` proves what it means.
`../runs/lean_support/e6_mirror.py` mirrors it index for index.

**Frames** (`EFrame`). A frame is the local structure `S ∪ W` of an excess configuration, as a
pattern `P` of Milestone 5 (`Cl.Pat`):
* core vertices `0, …, Sn-1` are `S` (a pentagon, a hexagon or `θ(3,3,3)`, `SPat`), followed by the
  ports `W` of the unmatched set `L`, in the order of `L`;
* core edges: the edges of `S`, the edges `v — port(v)` for `v ∈ L`, and a set `A` of edges inside
  `W`;
* stubs: the edges from the frame to the child `X = G − S − W`, `3 − (core degree)` copies of each
  core vertex, in increasing core index (`mkFrame`);
* `confs`: the configurations of `S` (a matching `μ` of `S` with `S − μ` acyclic), each as the pair
  `(cu, D)`: `cu` marks `S` and the ports in `W` of the unmatched vertices, `D` marks the stubs of
  the unmatched vertices whose ports are in `X`. The child `G − S − W(μ)` of the configuration is
  the glued graph minus the core vertices of `cu` and the ends of the stubs of `D`.

`allFrames` lists the frames: the configurations' unmatched sets up to the symmetry of `S`
(`C5`: `[4]`, `[2,3,4]`; `C6`: `[]`, `[4,5]`, `[2,5]`, `[2,3,4,5]`; `θ`: `[]`, `[1,2]`, `[1,4]`,
`[1,2,4,6]`), and every set `A` of pairs of `W` (as a bitmask over `pairsOf L`) with core degrees
at most `3`.

**Glued graphs.** For a frame, a list `B` of members (the components of `X`) and a placement
`q : stub ↦ (block, vertex)`, the glued graph lives on Milestone 5's frame vertices `FV`
(`inl u` for core vertex `u`, `inr (b, v)` for vertex `v` of block `b`), with adjacency `gAdj`.

**The check of a frame** (`frameCheck`): for every member combination `ks` (`combosOf`: one member
with deficiency equal to the number of stubs, or two members, one of them in `rich`, every member of
deficiency `≥ 4`, and `okN n` for the order `n`), either the core plus members already has a cycle
shorter than `g` (`rootPrune`, verified), or the recursion `gRec` over the placements passes. It
places the stubs one by one; a candidate `(b, v)` is skipped if `v` has no free capacity, if it
breaks the increasing order of the two stubs of one core vertex, or if the new edge closes a
cycle shorter than `g` (found by the untrusted `pSearch`, checked by Milestone 5's
`verifyCycle`). At a complete placement the **expansion sum** `gValX` (the sum over the
configurations of `pm(child)`, from the member `pm` tables) must be at most `2^((n−2)/3)`.
-/

namespace Eppstein

namespace XS

open Cl

/-! ### Masks and lists -/

/-- The mask of a list of bit positions. -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun acc v => acc ||| 2 ^ v) 0

/-- The set bits of `U` below `m`, in increasing order. -/
def bitsOf (m U : ℕ) : List ℕ := (List.range m).filter fun s => U.testBit s

/-- All pairs `(L[i], L[j])`, `i < j`. -/
def pairsOf : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairsOf l

/-- The elements of `l` selected by the bitmask `M`. -/
def selectBits (l : List (ℕ × ℕ)) (M : ℕ) : List (ℕ × ℕ) :=
  ((List.range l.length).filter fun j => M.testBit j).map fun j => l.getD j (0, 0)

/-- Lexicographic order on placements. -/
def lexLt (x y : ℕ × ℕ) : Bool := decide (x.1 < y.1) || (x.1 == y.1 && decide (x.2 < y.2))

/-! ### Frames -/

/-- An `S`-pattern: `Sn` vertices, its edges, the girth bound of the frames built on it, and its
configurations as the masks `L'` of the unmatched vertices (with multiplicity). -/
structure SPat where
  Sn : ℕ
  edges : List (ℕ × ℕ)
  g : ℕ
  confL : List ℕ

/-- A frame of the excess check. -/
structure EFrame where
  P : Pat
  Sn : ℕ
  g : ℕ
  confs : List (ℕ × ℕ)

instance : Inhabited EFrame := ⟨⟨⟨0, [], []⟩, 0, 0, []⟩⟩

/-- The core index of the port of `v ∈ L`. -/
def widx (Sn : ℕ) (L : List ℕ) (v : ℕ) : ℕ := Sn + L.idxOf v

/-- The core edges of the frame `(S, L, A)`. -/
def coreEdges (sp : SPat) (L : List ℕ) (A : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  sp.edges ++ L.map (fun v => (v, widx sp.Sn L v)) ++
    A.map fun p => (widx sp.Sn L p.1, widx sp.Sn L p.2)

/-- The core degree of `u`. -/
def cdegOf (r : ℕ) (ce : List (ℕ × ℕ)) (u : ℕ) : ℕ := Pat.cdeg ⟨r, ce, []⟩ u

/-- The frame of the unmatched set `L` and the edges `A` inside `W`. -/
def mkFrame (sp : SPat) (L : List ℕ) (A : List (ℕ × ℕ)) : EFrame :=
  let r := sp.Sn + L.length
  let ce := coreEdges sp L A
  let stubs := (List.range r).flatMap fun u => List.replicate (3 - cdegOf r ce u) (u, 0)
  let P : Pat := ⟨r, ce, stubs⟩
  let stubOf : ℕ → ℕ := fun v => ((List.range P.m).find? fun s => P.sc s == v).getD 0
  let confs := sp.confL.map fun Lp =>
    (maskOf (List.range sp.Sn) ||| maskOf ((L.filter fun v => Lp.testBit v).map (widx sp.Sn L)),
      maskOf (((List.range sp.Sn).filter fun v => Lp.testBit v && !L.contains v).map stubOf))
  ⟨P, sp.Sn, sp.g, confs⟩

/-- Every core degree is at most `3`. -/
def degOK (fr : EFrame) : Bool := (List.range fr.P.r).all fun u => decide (fr.P.cdeg u ≤ 3)

/-- The frames of `S` for the unmatched sets `Ls`: every set `A` of pairs of `W` (a sublist of
`pairsOf L`, in the order of `List.sublists`, i.e. of the bitmask of `A`) with core degrees ≤ 3. -/
def framesOf (sp : SPat) (Ls : List (List ℕ)) : List EFrame :=
  Ls.flatMap fun L =>
    (pairsOf L).sublists.filterMap fun A =>
      let fr := mkFrame sp L A
      if degOK fr then some fr else none

/-- The pentagon (`pent` of `EppsteinExpFrames`; configurations in the order of `pent.confMus`, as
masks of `pent.confL`). -/
def spC5 : SPat := ⟨5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 5, [28, 25, 19, 16, 7, 4, 1, 14, 8, 2]⟩

/-- The hexagon (`hex`; configurations in the order of `hex.confMus`). -/
def spC6 : SPat :=
  ⟨6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], 6,
    [60, 57, 51, 48, 39, 36, 33, 15, 12, 9, 3, 0, 30, 24, 18, 6, 0]⟩

/-- `θ(3,3,3)` (`theta`): hubs `0`, `3`, paths `0-1-2-3`, `0-5-4-3`, `0-6-7-3`; configurations in
the order of `theta.confMus`. -/
def spTh : SPat :=
  ⟨8, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (6, 7), (7, 3)], 6,
    [228, 192, 210, 192, 178, 166, 160, 130, 48, 36, 0, 18, 6, 0, 116, 68, 86, 80, 48, 6, 0]⟩

/-- The unmatched sets of the frames (representatives under the symmetries of `S`). -/
def repsC5 : List (List ℕ) := [[4], [2, 3, 4]]
def repsC6 : List (List ℕ) := [[], [4, 5], [2, 5], [2, 3, 4, 5]]
def repsTh : List (List ℕ) := [[], [1, 2], [1, 4], [1, 2, 4, 6]]

/-- **All frames** (101). -/
def allFrames : List EFrame :=
  framesOf spC5 repsC5 ++ framesOf spC6 repsC6 ++ framesOf spTh repsTh

/-! ### Frame well-formedness (checked) -/

/-- Stubs of one core vertex are consecutive, at most two of them. -/
def stubsOK (P : Pat) : Bool :=
  (List.range P.m).all fun s => (List.range P.m).all fun s' =>
    !(P.sc s == P.sc s' && decide (s < s')) || s' == s + 1

/-- The configuration masks: `D` only marks stubs, at core vertices marked in `cu`. -/
def confsOK (fr : EFrame) : Bool :=
  fr.confs.all fun cd => decide (cd.2 < 2 ^ fr.P.m) &&
    (List.range fr.P.m).all fun s => !cd.2.testBit s || cd.1.testBit (fr.P.sc s)

/-- Each core vertex `u` has `3 − (core degree of u)` stubs. -/
def stubCountOK (P : Pat) : Bool :=
  (List.range P.r).all fun u => ((List.range P.m).filter fun s => P.sc s == u).length == 3 - P.cdeg u

/-- **Well-formedness of a frame** (stubs have no required degree). -/
def frameWF (fr : EFrame) : Bool :=
  fr.P.wf && stubsOK fr.P && confsOK fr && ((List.range fr.P.m).all fun s => fr.P.req s == 0) &&
    degOK fr && stubCountOK fr.P

/-! ### Glued graphs -/

/-- Adjacency of the glued graph: core edges, member edges inside each block, and the stubs
`s < i`, stub `s` joining core vertex `sc s` to member vertex `q s`. -/
def gAdj (P : Pat) (B : List Mem) (i : ℕ) (q : ℕ → ℕ × ℕ) : FV → FV → Bool
  | .inl u, .inl v => P.cA u v
  | .inl u, .inr p => (List.range i).any fun s => P.sc s == u && q s == p
  | .inr p, .inl u => (List.range i).any fun s => P.sc s == u && q s == p
  | .inr p, .inr p' => p.1 == p'.1 && (B.getD p.1 default).adjB p.2 p'.2

/-- The vertices of the glued graph. -/
def gVerts (P : Pat) (B : List Mem) : List FV :=
  (List.range P.r).map Sum.inl ++
    (List.range B.length).flatMap fun b => (List.range (B.getD b default).n).map fun v => Sum.inr (b, v)

/-! ### The expansion sum -/

/-- Clear the bits `sb[s]` (the ends of the stubs `s ∈ l`) from the mask `ms`; `none` if a bit is
already clear (two stubs of `l` end at the same member vertex). -/
def clrList (sb : Array ℕ) : List ℕ → ℕ → Option ℕ
  | [], ms => some ms
  | s :: l, ms => if ms &&& sb.getD s 0 == 0 then none else clrList sb l (ms ^^^ sb.getD s 0)

/-- **The core expansion with masks** (`glAux` of Milestone 5, evaluated): expand the core vertices
of the list `l` not marked in `cu`, each matched to an unmarked core neighbour or through one of its
stubs to a member vertex still present in `ms`; at the end, `lv ms` (the product of the members'
`pm` table entries). `cnbA[i]`: the core neighbours of `i`; `stA[i]`: the stubs at `i`; `sb[s]`: the
bit of the end of stub `s` in the mask of member vertices. -/
def gExp (cnbA stA : Array (List ℕ)) (sb : Array ℕ) (lv : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, ms => lv ms
  | i :: l, cu, ms =>
    if cu.testBit i then gExp cnbA stA sb lv l cu ms
    else
      (cnbA.getD i []).foldl (fun acc j =>
          acc + if cu.testBit j then 0 else gExp cnbA stA sb lv l (cu ||| 2 ^ i ||| 2 ^ j) ms) 0 +
        (stA.getD i []).foldl (fun acc s =>
          acc + if ms &&& sb.getD s 0 == 0 then 0
            else gExp cnbA stA sb lv l (cu ||| 2 ^ i) (ms ^^^ sb.getD s 0)) 0

/-- The product of the members' `pm` table entries at the mask `ms` of the remaining member
vertices; `blks` lists, per block, its table, its offset in the mask and its full mask. -/
def leafProd (blks : List (Array ℕ × ℕ × ℕ)) (ms : ℕ) : ℕ :=
  blks.foldl (fun p x => p * x.1.getD ((ms >>> x.2.1) &&& x.2.2) 0) 1

/-- **The expansion sum** of a placement: over the configurations `(cu, stubs of D, unmarked core
vertices)`, the core expansion `gExp` from the member mask with the ends of `D` removed (`0` if
two coincide). -/
def gValX (cnbA stA : Array (List ℕ)) (confsB : List (ℕ × List ℕ × List ℕ)) (sb : Array ℕ)
    (blks : List (Array ℕ × ℕ × ℕ)) (full : ℕ) : ℕ :=
  confsB.foldl (fun acc cd => acc + match clrList sb cd.2.1 full with
    | some ms => gExp cnbA stA sb (leafProd blks) cd.2.2 cd.1 ms
    | none => 0) 0

/-- The core neighbour lists of a pattern. -/
def cnbOf (P : Pat) : Array (List ℕ) := ((List.range P.r).map fun i => (List.range P.r).filter (P.cA i)).toArray

/-- The stub lists of the core vertices of a pattern. -/
def stOf (P : Pat) : Array (List ℕ) :=
  ((List.range P.r).map fun i => (List.range P.m).filter fun s => P.sc s == i).toArray

/-- The configurations with the stub lists of their masks `D` and the core vertices left unmarked
by `cu`. -/
def confsBits (fr : EFrame) : List (ℕ × List ℕ × List ℕ) :=
  fr.confs.map fun cd => (cd.1, bitsOf fr.P.m cd.2, (List.range fr.P.r).filter fun u => !cd.1.testBit u)

/-! ### The recursion over placements -/

/-- Untrusted search for a path of at most `d` steps from `x` to `tgt` in the adjacency `adjA`;
returns the cycle `tgt :: x :: …` closed by the edge `tgt — x`. -/
def pSearch (adjA : Array (List ℕ)) (tgt : ℕ) : ℕ → List ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | d + 1, path, x => (adjA.getD x []).findSome? fun y =>
      if y == tgt then some (tgt :: path.reverse)
      else if path.contains y then none
      else pSearch adjA tgt d (y :: path) y

/-- The data of one combination. -/
structure GCtx where
  P : Pat
  g : ℕ
  B : List Mem
  MB : List MemC
  slots : List (ℕ × ℕ)
  off : List ℕ
  verts : List FV
  vs : Array FV
  cnbA : Array (List ℕ)
  stA : Array (List ℕ)
  confsB : List (ℕ × List ℕ × List ℕ)
  blks : List (Array ℕ × ℕ × ℕ)
  full : ℕ
  bound : ℕ

/-- The index of member vertex `(b, v)` (core vertices are `0, …, r-1`). -/
def GCtx.idx (c : GCtx) (bv : ℕ × ℕ) : ℕ := c.P.r + c.off.getD bv.1 0 + bv.2

/-- The mask bits of the ends of the stubs of a placement. -/
def sbOf (off : List ℕ) (q : List (ℕ × ℕ)) : Array ℕ := (q.map fun bv => 2 ^ (off.getD bv.1 0 + bv.2)).toArray

/-- The leaf test: the expansion sum is at most the bound. -/
def GCtx.leaf (c : GCtx) (q : List (ℕ × ℕ)) : Bool :=
  decide (gValX c.cnbA c.stA c.confsB (sbOf c.off q) c.blks c.full ≤ c.bound)

/-- A candidate `bv` for the next stub is skipped: no capacity left, wrong order, or a verified
short cycle through the new edge. -/
def GCtx.skip (c : GCtx) (q : List (ℕ × ℕ)) (adjA : Array (List ℕ)) (bv : ℕ × ℕ) : Bool :=
  let i := q.length
  let u := c.P.sc i
  decide (3 - (c.MB.getD bv.1 default).dA.getD bv.2 0 ≤ q.count bv) ||
    (decide (0 < i) && c.P.sc (i - 1) == u && !lexLt (q.getD (i - 1) (0, 0)) bv) ||
    (match pSearch adjA u (c.g - 2) [c.idx bv] (c.idx bv) with
      | some cyc =>
        let qa := (q ++ [bv]).toArray
        verifyCycle (gAdj c.P c.B (i + 1) fun s => qa.getD s (0, 0)) c.verts c.g
          (cyc.map fun j => c.vs.getD j (Sum.inl 0))
      | none => false)

/-- **The recursion**: every placement extending the prefix `q` passes the leaf test, unless it
is skipped. -/
def gRec (c : GCtx) : ℕ → List (ℕ × ℕ) → Array (List ℕ) → Bool
  | 0, _, _ => true
  | fuel + 1, q, adjA =>
    if q.length = c.P.m then c.leaf q
    else c.slots.all fun bv =>
      c.skip q adjA bv ||
        gRec c fuel (q ++ [bv])
          ((adjA.modify (c.P.sc q.length) (c.idx bv :: ·)).modify (c.idx bv) (c.P.sc q.length :: ·))

/-! ### The check of one combination -/

/-- Neighbours in the core plus members (no stubs), for the root search. -/
def nb0 (P : Pat) (MB : List MemC) : FV → List FV
  | .inl u => ((List.range P.r).filter (P.cA u)).map Sum.inl
  | .inr p => ((MB.getD p.1 default).nbL.getD p.2 []).map fun j => Sum.inr (p.1, j)

/-- The root: the core plus members already has a (verified) cycle shorter than `g`. -/
def rootPrune (P : Pat) (B : List Mem) (MB : List MemC) (g : ℕ) (verts : List FV) : Bool :=
  match findCycle (nb0 P MB) verts g with
  | some cyc => verifyCycle (gAdj P B 0 fun _ => (0, 0)) verts g cyc
  | none => false

/-- The block offsets. -/
def offsOf (B : List Mem) : List ℕ := (List.range B.length).map fun b => ((B.take b).map (·.n)).sum

/-- The initial (untrusted) adjacency array: core and member edges. -/
def adj0 (P : Pat) (MB : List MemC) (off : List ℕ) : Array (List ℕ) :=
  (((List.range P.r).map fun u => (List.range P.r).filter (P.cA u)) ++
    (List.range MB.length).flatMap fun b =>
      (List.range (MB.getD b default).M.n).map fun v =>
        ((MB.getD b default).nbL.getD v []).map fun j => P.r + off.getD b 0 + j).toArray

/-- The data of the member combination `ks` on a frame (`cnbA`, `stA`, `confsB`: the frame's
precomputed data). -/
def mkCtx (MS : List Mem) (MC : List MemC) (fr : EFrame) (cnbA stA : Array (List ℕ))
    (confsB : List (ℕ × List ℕ × List ℕ)) (ks : List ℕ) : GCtx :=
  let B := ks.map fun k => MS.getD k default
  let MB := ks.map fun k => MC.getD k default
  let off := offsOf B
  ⟨fr.P, fr.g, B, MB,
    (List.range B.length).flatMap (fun b => ((MB.getD b default).fr).map fun v => (b, v)),
    off, gVerts fr.P B, (gVerts fr.P B).toArray, cnbA, stA, confsB,
    (List.range MB.length).map (fun b =>
      ((MB.getD b default).T, off.getD b 0, 2 ^ (MB.getD b default).M.n - 1)),
    2 ^ (B.map (·.n)).sum - 1, 2 ^ ((fr.P.r + (B.map (·.n)).sum - 2) / 3)⟩

/-- **The check of one member combination `ks` on a frame.** -/
def comboCheck (MS : List Mem) (MC : List MemC) (fr : EFrame) (cnbA stA : Array (List ℕ))
    (confsB : List (ℕ × List ℕ × List ℕ)) (ks : List ℕ) : Bool :=
  let c := mkCtx MS MC fr cnbA stA confsB ks
  rootPrune c.P c.B c.MB c.g c.verts || gRec c (c.P.m + 1) [] (adj0 c.P c.MB c.off)

/-! ### Member combinations -/

/-- The deficiency `3n − 2e` of a compiled member. -/
def defOf (C : MemC) : ℕ := 3 * C.M.n - C.ds

/-- The member combinations of a frame with `r` core vertices and `m` stubs: one member of
deficiency `m`, or two members `k₁ ≤ k₂`, one of them in `rich`, of deficiencies adding up to `m`;
every member of deficiency `≥ 4`, and `okN` of the order. -/
def combosOf (MC : List MemC) (okN : ℕ → Bool) (rich : List ℕ) (r m : ℕ) : List (List ℕ) :=
  ((List.range MC.length).filter fun k =>
      defOf (MC.getD k default) == m && decide (4 ≤ defOf (MC.getD k default)) &&
        okN (r + (MC.getD k default).M.n)).map (fun k => [k]) ++
    (List.range MC.length).flatMap fun k₁ =>
      ((List.range MC.length).filter fun k₂ =>
        decide (k₁ ≤ k₂) && defOf (MC.getD k₁ default) + defOf (MC.getD k₂ default) == m &&
          decide (4 ≤ defOf (MC.getD k₁ default)) && decide (4 ≤ defOf (MC.getD k₂ default)) &&
          (rich.contains k₁ || rich.contains k₂) &&
          okN (r + (MC.getD k₁ default).M.n + (MC.getD k₂ default).M.n)).map fun k₂ => [k₁, k₂]

/-! ### The check -/

/-- **The check of a frame.** -/
def frameCheck (MS : List Mem) (MC : List MemC) (okN : ℕ → Bool) (rich : List ℕ)
    (fr : EFrame) : Bool :=
  frameWF fr &&
    let cnbA := cnbOf fr.P
    let stA := stOf fr.P
    let confsB := confsBits fr
    (combosOf MC okN rich fr.P.r fr.P.m).all fun ks => comboCheck MS MC fr cnbA stA confsB ks

/-- **The excess check** of the frames `lo ≤ j < hi` of `frames`. -/
def excessCheck (MS : List Mem) (frames : List EFrame) (okN : ℕ → Bool) (rich : List ℕ)
    (lo hi : ℕ) : Bool :=
  let MC := MS.map compile
  ((frames.drop lo).take (hi - lo)).all (frameCheck MS MC okN rich)

/-- `n ≥ 26` and `n ≡ 2 (mod 6)`. -/
def okE6 (n : ℕ) : Bool := decide (26 ≤ n) && n % 6 == 2

/-- `n = 20`. -/
def okN20 (n : ℕ) : Bool := n == 20

/-- The members `K₂`, `C₆`, `J` of `E*` (indices in `MSBStar`). -/
def richBStar : List ℕ := [0, 2, 4]

end XS

end Eppstein
