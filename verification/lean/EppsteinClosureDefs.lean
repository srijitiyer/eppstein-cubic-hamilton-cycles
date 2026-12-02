import EppsteinFrames
import Std.Data.HashMap

/-!
# The closure checker: computable definitions (Milestone 5)

The closure checks of Theorems B, B\* and D5 (`proof.md` Part A, Lemma 3; §E1; D5) are one Boolean
function, `Cl.checkPat`, run by `native_decide` in the closure files. This file only defines it;
`EppsteinClosureLemmas` and `EppsteinClosureSound` prove what it means.

**Data.**
* A *member* (`Mem`) is a graph on `0, …, n-1` given by an edge list. Its proof-layer graph on
  `Fin n` is `Mem.w`. `compile` precomputes degrees, neighbour lists, free vertices, a BFS order
  and the table `pmTable` of `pm(M[mask])` for every vertex mask (bitmask DP, expansion at the
  lowest set bit).
* A *pattern* (`Pat`) is the core of a family: `r` core vertices with the core edges, and the stub
  list `(core vertex, required degree of the far end, 0 = none)` (the `CORES` table of
  `closure_fast.py`).

**The check** (`checkPat MS P g thr klo khi`), as in `../runs/lean_support/closure_mirror.py`:
* `rgfs m`: the partitions of the stubs into blocks, as maps `a` with `a s ≤ s` and
  `a (a s) = a s` (`a s` is the least stub of the block of `s`; the blocks are the stubs with
  `a s = s`, the *representatives*);
* per representative `ρ` and member `k`: the valid placements of the block's stubs on the member
  (`cands`, `validPl`) grouped by their *interface vector* (`vecOf`: one entry per stub mask
  `U < 2^m`, `pm(M − ends(U ∩ block))`, or `0` if two stubs of `U` share an end);
* for each combination of a (member, vector) per block (`allCombos`): the order `v`, the edge count
  `e`, and `val = ∑_{U ∈ glTerms P} ∏_ρ vec_ρ(U)`, the perfect matchings by expansion of the core
  vertices (`glTerms`). If `thr val e v` fails, every placement of the combination is rebuilt as a
  frame (`fverts`, `fadj`) and must contain a cycle shorter than `g` (`findCycle`, checked by
  `verifyCycle`) or be isomorphic to a member (`isoSearch`, checked by `verifyIso`).

The searches `findCycle` and `isoSearch` are untrusted: only their verification enters the proofs.
-/

namespace Eppstein

namespace Cl

/-! ### Bits and sums -/

/-- The least `i ≥ i₀`, `i < i₀ + k`, with bit `i` of `mask` set (or `i₀ + k`). -/
def lowBitAux (mask : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k + 1, i => if mask.testBit i then i else lowBitAux mask k (i + 1)

/-- The lowest set bit of `mask` below `n` (`n` if there is none). -/
def lowBit (mask n : ℕ) : ℕ := lowBitAux mask n 0

/-- `∑_{y < n} f y`. -/
def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumRange f k + f k

/-! ### Members -/

/-- A member of an exceptional list: a graph on `0, …, n-1` given by an edge list. -/
structure Mem where
  n : ℕ
  edges : List (ℕ × ℕ)
deriving Inhabited

namespace Mem

/-- Adjacency (symmetric and irreflexive by construction). -/
def adjB (M : Mem) (i j : ℕ) : Bool :=
  (i != j) && M.edges.any fun e => (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

theorem adjB_comm (M : Mem) (i j : ℕ) : M.adjB i j = M.adjB j i := by
  unfold adjB
  rw [bne_comm]
  congr 1
  congr 1
  funext e
  rw [Bool.or_comm]

theorem adjB_self (M : Mem) (i : ℕ) : M.adjB i i = false := by
  simp [adjB]

/-- The degree of `i` among `0, …, n-1`. -/
def deg (M : Mem) (i : ℕ) : ℕ := ((List.range M.n).filter (M.adjB i)).length

/-- The degree sum `2e`. -/
def degSum (M : Mem) : ℕ := ((List.range M.n).map M.deg).sum

/-- The neighbour mask of `i`. -/
def nbMask (M : Mem) (i : ℕ) : ℕ :=
  ((List.range M.n).filter (M.adjB i)).foldl (fun acc j => acc ||| 2 ^ j) 0

/-- The vertices of degree at most 2 (the possible stub ends). -/
def free (M : Mem) : List ℕ := (List.range M.n).filter fun v => M.deg v < 3

/-- The member graph on `Fin k` (used with `k = n`). -/
def w (M : Mem) (k : ℕ) : Sym2 (Fin k) → ℕ :=
  Sym2.lift ⟨fun i j => if M.adjB i.1 j.1 then 1 else 0, fun i j => by
    simp only [adjB_comm M i.1 j.1]⟩

end Mem

/-- One step of the `pm` table: the entry of `mask`, from the entries of smaller masks
(expansion at the lowest vertex `x` of `mask`). -/
def pmStep (nb : Array ℕ) (n : ℕ) (T : Array ℕ) (mask : ℕ) : ℕ :=
  if mask = 0 then 1 else
    let x := lowBit mask n
    let rest := mask ^^^ 2 ^ x
    let cand := rest &&& nb.getD x 0
    sumRange (fun y => if cand.testBit y then T.getD (rest ^^^ 2 ^ y) 0 else 0) n

/-- The table of `pm(M[mask])` for all masks `< 2^n`. -/
def pmTableOf (nb : Array ℕ) (n : ℕ) : Array ℕ :=
  (List.range (2 ^ n)).foldl (fun T mask => T.push (pmStep nb n T mask)) #[]

/-- One step of the `pm` table summing over the neighbour list of the lowest vertex (the form
used by `compile`; it equals `pmStep`, `pmStepL_eq`). -/
def pmStepL (nbL : Array (List ℕ)) (n : ℕ) (T : Array ℕ) (mask : ℕ) : ℕ :=
  if mask = 0 then 1 else
    let x := lowBit mask n
    let rest := mask ^^^ 2 ^ x
    ((nbL.getD x []).map fun y => if rest.testBit y then T.getD (rest ^^^ 2 ^ y) 0 else 0).sum

/-- The table of `pm(M[mask])` for all masks `< 2^n`, from neighbour lists. -/
def pmTableL (nbL : Array (List ℕ)) (n : ℕ) : Array ℕ :=
  (List.range (2 ^ n)).foldl (fun T mask => T.push (pmStepL nbL n T mask)) #[]

/-- A member with precomputed data. -/
structure MemC where
  M : Mem
  ds : ℕ
  dA : Array ℕ
  nbL : Array (List ℕ)
  fr : List ℕ
  T : Array ℕ
  ord : List (ℕ × ℕ)
deriving Inhabited

/-- Breadth-first order from vertex `0`, as pairs `(vertex, parent)`. -/
def bfsAux (M : Mem) : ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | k + 1, x :: queue, acc =>
    let new := (List.range M.n).filter fun y => M.adjB x y && !(acc.any fun p => p.1 == y)
    bfsAux M k (queue ++ new) (acc ++ new.map fun y => (y, x))

def bfsOrder (M : Mem) : List (ℕ × ℕ) := bfsAux M (M.n + 1) [0] [(0, 0)]

/-- Precompute the data of a member. -/
def compile (M : Mem) : MemC :=
  let nbL := ((List.range M.n).map fun i => (List.range M.n).filter (M.adjB i)).toArray
  { M := M
    ds := M.degSum
    dA := ((List.range M.n).map M.deg).toArray
    nbL := nbL
    fr := M.free
    T := pmTableL nbL M.n
    ord := bfsOrder M }

/-! ### Patterns -/

/-- The core of a family: `r` core vertices `0, …, r-1`, the core edges, and the stubs
`(core vertex, required degree of the far end or 0)`. -/
structure Pat where
  r : ℕ
  cedges : List (ℕ × ℕ)
  stubs : List (ℕ × ℕ)

namespace Pat

def m (P : Pat) : ℕ := P.stubs.length

/-- The core vertex of stub `s`. -/
def sc (P : Pat) (s : ℕ) : ℕ := (P.stubs.getD s (0, 0)).1

/-- The required degree of the far end of stub `s` (`0`: none). -/
def req (P : Pat) (s : ℕ) : ℕ := (P.stubs.getD s (0, 0)).2

/-- Core adjacency. -/
def cA (P : Pat) (u v : ℕ) : Bool :=
  (u != v) && P.cedges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

theorem cA_comm (P : Pat) (u v : ℕ) : P.cA u v = P.cA v u := by
  unfold cA
  rw [bne_comm]
  congr 1
  congr 1
  funext e
  rw [Bool.or_comm]

theorem cA_self (P : Pat) (u : ℕ) : P.cA u u = false := by
  simp [cA]

def cdeg (P : Pat) (u : ℕ) : ℕ := ((List.range P.r).filter (P.cA u)).length

def cdegSum (P : Pat) : ℕ := ((List.range P.r).map P.cdeg).sum

/-- Every stub starts at a core vertex. -/
def wf (P : Pat) : Bool := (List.range P.m).all fun s => decide (P.sc s < P.r)

end Pat

/-! ### Perfect matchings by expansion of the core vertices -/

/-- The stub masks of the expansion of the core vertices `r - k, …, r - 1`, given the used core
vertices `cu` and the used stubs `U` (with multiplicity). -/
def glAux (P : Pat) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, U => [U]
  | k + 1, cu, U =>
    if cu.testBit (P.r - (k + 1)) then glAux P k cu U
    else
      ((List.range P.r).filter fun j => P.cA (P.r - (k + 1)) j && !cu.testBit j).flatMap
          (fun j => glAux P k (cu ||| 2 ^ (P.r - (k + 1)) ||| 2 ^ j) U) ++
        ((List.range P.m).filter fun s => P.sc s == P.r - (k + 1)).flatMap
          (fun s => glAux P k (cu ||| 2 ^ (P.r - (k + 1))) (U ||| 2 ^ s))

/-- The gluing terms: `pm(H) = ∑_{U ∈ glTerms P} pm(child − ends(U))`. -/
def glTerms (P : Pat) : List ℕ := glAux P P.r 0 0

/-! ### Partitions of the stubs -/

/-- All lists of length `m` with entries `< k`. -/
def allLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, k => (List.range k).flatMap fun x => (allLists m k).map (x :: ·)

/-- `a` is a partition of `0, …, m-1` in normal form: `a s ≤ s` and `a (a s) = a s`. -/
def isRgf (m : ℕ) (a : List ℕ) : Bool :=
  a.length == m &&
    (List.range m).all fun s => decide (a.getD s 0 ≤ s) && a.getD (a.getD s 0) 0 == a.getD s 0

def rgfs (m : ℕ) : List (List ℕ) := (allLists m m).filter (isRgf m)

/-! ### Placements and interface vectors -/

/-- The product of a list of option lists. -/
def prodLists : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | o :: os => o.flatMap fun x => (prodLists os).map (x :: ·)

/-- The placement candidates of block `ρ` on a member: a free vertex for each stub of the block,
`0` for the other stubs. -/
def cands (P : Pat) (C : MemC) (a : ℕ → ℕ) (ρ : ℕ) : List (List ℕ) :=
  prodLists ((List.range P.m).map fun s => if a s == ρ then C.fr else [0])

/-- The stubs of block `ρ`. -/
def blk (P : Pat) (a : ℕ → ℕ) (ρ : ℕ) : List ℕ := (List.range P.m).filter fun s => a s == ρ

/-- A placement is valid: degrees at most 3, required degrees met, and stubs at the same core
vertex end at different vertices. -/
def validPl (P : Pat) (C : MemC) (a : ℕ → ℕ) (ρ : ℕ) (q : List ℕ) : Bool :=
  let B := blk P a ρ
  let cnt := fun v => (B.filter fun s => q.getD s 0 == v).length
  ((List.range C.M.n).all fun v => decide (C.dA.getD v 0 + cnt v ≤ 3)) &&
    (B.all fun s => P.req s == 0 || C.dA.getD (q.getD s 0) 0 + cnt (q.getD s 0) == P.req s) &&
    (B.all fun s => B.all fun s' =>
      !(decide (s < s')) || P.sc s != P.sc s' || q.getD s 0 != q.getD s' 0)

/-- The mask of the member vertices left after deleting the ends of the stubs `L`. -/
def remMask (n : ℕ) (L : List ℕ) (q : List ℕ) : ℕ :=
  L.foldl (fun r s => r ^^^ 2 ^ q.getD s 0) (2 ^ n - 1)

/-- The interface vector of a placement: entry `U` is `pm(M − ends(U ∩ block))`, or `0` if two
stubs of `U ∩ block` share an end. -/
def vecOf (P : Pat) (C : MemC) (a : ℕ → ℕ) (ρ : ℕ) (q : List ℕ) : List ℕ :=
  (List.range (2 ^ P.m)).map fun U =>
    let L := (blk P a ρ).filter fun s => U.testBit s
    if (L.map fun s => q.getD s 0).Nodup then C.T.getD (remMask C.M.n L q) 0 else 0

/-- The valid placements of block `ρ` on a member, grouped by interface vector. -/
def groupsOf (P : Pat) (C : MemC) (a : ℕ → ℕ) (ρ : ℕ) : List (List ℕ × List (List ℕ)) :=
  ((cands P C a ρ).foldl (fun (h : Std.HashMap (List ℕ) (List (List ℕ))) q =>
    if validPl P C a ρ q then
      h.insert (vecOf P C a ρ q) (q :: h.getD (vecOf P C a ρ q) [])
    else h) ∅).toList

/-- A choice for one block: a member `k` (with its order and degree sum), an interface vector and
the placements with that vector. -/
structure BC where
  k : ℕ
  n : ℕ
  ds : ℕ
  vec : Array ℕ
  qs : List (List ℕ)
deriving Inhabited

def dummyBC : BC := ⟨0, 0, 0, #[], [[]]⟩

/-- The choices of block `ρ`: every member, every vector. -/
def blockList (MC : List MemC) (P : Pat) (a : ℕ → ℕ) (ρ : ℕ) : List BC :=
  (List.range MC.length).flatMap fun k =>
    (groupsOf P (MC.getD k default) a ρ).map fun g =>
      ⟨k, (MC.getD k default).M.n, (MC.getD k default).ds, g.1.toArray, g.2⟩

/-- The choices for every stub: the blocks of the representatives (the first block restricted to
members `klo ≤ k < khi`), a dummy for the other stubs. -/
def choices (MC : List MemC) (P : Pat) (a : ℕ → ℕ) (klo khi : ℕ) : List (List BC) :=
  (List.range P.m).map fun s =>
    if a s == s then
      (blockList MC P a s).filter fun b => s != 0 || (decide (klo ≤ b.k) && decide (b.k < khi))
    else [dummyBC]

/-- `f` holds for every choice of one element from each list. -/
def allCombos {α : Type} : List (List α) → (List α → Bool) → Bool
  | [], f => f []
  | L :: Ls, f => L.all fun x => allCombos Ls fun xs => f (x :: xs)

/-! ### Frames -/

/-- Frame vertices: `inl u` for core vertex `u`, `inr (ρ, i)` for vertex `i` of the member of
block `ρ`. -/
abbrev FV := ℕ ⊕ (ℕ × ℕ)

/-- Frame adjacency. -/
def fadj (MS : List Mem) (P : Pat) (a kOf q : ℕ → ℕ) : FV → FV → Bool
  | .inl u, .inl v => P.cA u v
  | .inl u, .inr p => (List.range P.m).any fun s => P.sc s == u && a s == p.1 && q s == p.2
  | .inr p, .inl u => (List.range P.m).any fun s => P.sc s == u && a s == p.1 && q s == p.2
  | .inr p, .inr p' => p.1 == p'.1 && (MS.getD (kOf p.1) default).adjB p.2 p'.2

/-- Frame vertices. -/
def fverts (MS : List Mem) (P : Pat) (a kOf : ℕ → ℕ) : List FV :=
  (List.range P.r).map Sum.inl ++
    ((List.range P.m).filter fun s => a s == s).flatMap fun ρ =>
      (List.range (MS.getD (kOf ρ) default).n).map fun i => Sum.inr (ρ, i)

/-- Frame neighbours (for the searches only). -/
def fnb (MC : List MemC) (P : Pat) (a kOf q : ℕ → ℕ) : FV → List FV
  | .inl u => ((List.range P.r).filter (P.cA u)).map Sum.inl ++
      ((List.range P.m).filter fun s => P.sc s == u).map fun s => Sum.inr (a s, q s)
  | .inr p => (((MC.getD (kOf p.1) default).nbL.getD p.2 []).map fun j => Sum.inr (p.1, j)) ++
      ((List.range P.m).filter fun s => a s == p.1 && q s == p.2).map fun s => Sum.inl (P.sc s)

/-- Depth-limited search for a cycle through `v0`; `path` is the reversed path from `v0` to `x`. -/
def dfsCyc (nb : FV → List FV) (v0 : FV) : ℕ → List FV → FV → Option (List FV)
  | 0, _, _ => none
  | k + 1, path, x =>
    (nb x).findSome? fun y =>
      if y == v0 && decide (3 ≤ path.length) then some path.reverse
      else if path.contains y then none
      else dfsCyc nb v0 k (y :: path) y

/-- A cycle with fewer than `g` vertices, if the search finds one. -/
def findCycle (nb : FV → List FV) (verts : List FV) (g : ℕ) : Option (List FV) :=
  verts.findSome? fun v0 => dfsCyc nb v0 (g - 1) [v0] v0

/-- Consecutive vertices are distinct and adjacent. -/
def chainB (adj : FV → FV → Bool) : FV → List FV → Bool
  | _, [] => true
  | x, y :: l => !(decide (x = y)) && adj x y && chainB adj y l

/-- `c` is a cycle with at least 3 and fewer than `g` vertices, all frame vertices. -/
def verifyCycle (adj : FV → FV → Bool) (verts : List FV) (g : ℕ) : List FV → Bool
  | [] => false
  | x :: t => decide (2 ≤ t.length) && decide (t.length + 1 < g) && decide (x :: t).Nodup &&
      (x :: t).all (fun z => verts.any fun v => decide (v = z)) && chainB adj x (t ++ [x])

/-- Backtracking isomorphism search, in the breadth-first order of the member. -/
def isoAux (M : Mem) (adjF : FV → FV → Bool) (nbF : FV → List FV) (verts : List FV) :
    List (ℕ × ℕ) → List (ℕ × FV) → Option (List (ℕ × FV))
  | [], asg => some asg
  | (u, p) :: rest, asg =>
    let cs := match asg.find? (fun z => z.1 == p) with
      | some z => nbF z.2
      | none => verts
    cs.findSome? fun x =>
      if asg.any (fun z => z.2 == x) then none
      else if asg.all (fun z => M.adjB u z.1 == adjF x z.2) then
        isoAux M adjF nbF verts rest ((u, x) :: asg)
      else none

/-- An isomorphism from a member to the frame, if the search finds one. -/
def isoSearch (MC : List MemC) (adjF : FV → FV → Bool) (nbF : FV → List FV) (verts : List FV) :
    Option (ℕ × List FV) :=
  let N := verts.length
  let ds := (verts.map fun x => (nbF x).length).sum
  (List.range MC.length).findSome? fun k =>
    let C := MC.getD k default
    if C.M.n == N && C.ds == ds then
      match isoAux C.M adjF nbF verts C.ord [] with
      | some asg => some (k, (List.range C.M.n).map fun i =>
          ((asg.find? fun z => z.1 == i).map (·.2)).getD (Sum.inl 0))
      | none => none
    else none

/-- `σ` is an isomorphism from member `k` onto the frame. -/
def verifyIso (MS : List Mem) (adj : FV → FV → Bool) (verts : List FV) (k : ℕ) (σ : List FV) :
    Bool :=
  let M := MS.getD k default
  decide (k < MS.length) && σ.length == M.n && verts.length == M.n && decide σ.Nodup &&
    decide verts.Nodup && σ.all (fun z => verts.any fun v => decide (v = z)) &&
    (List.range M.n).all fun i => (List.range M.n).all fun j =>
      M.adjB i j == adj (σ.getD i (Sum.inl 0)) (σ.getD j (Sum.inl 0))

/-- **The check of one flagged frame**: a cycle shorter than `g`, or an isomorphism to a member. -/
def frameOK (MC : List MemC) (P : Pat) (g : ℕ) (a kOf q : ℕ → ℕ) : Bool :=
  let MS := MC.map (·.M)
  let verts := fverts MS P a kOf
  let adjF := fadj MS P a kOf q
  let nbF := fnb MC P a kOf q
  (match findCycle nbF verts g with
    | some cyc => verifyCycle adjF verts g cyc
    | none => false) ||
  (match isoSearch MC adjF nbF verts with
    | some kσ => verifyIso MS adjF verts kσ.1 kσ.2
    | none => false)

/-! ### The check -/

/-- The check of one combination of block choices. -/
def comboOK (MC : List MemC) (P : Pat) (g : ℕ) (thr : ℕ → ℕ → ℕ → Bool) (cds : ℕ)
    (gl : List ℕ) (a : ℕ → ℕ) (reps : List ℕ) (combo : List BC) : Bool :=
  let v := P.r + (reps.map fun s => (combo.getD s dummyBC).n).sum
  let e := (cds + 2 * P.m + (reps.map fun s => (combo.getD s dummyBC).ds).sum) / 2
  let val := (gl.map fun U => (reps.map fun s => (combo.getD s dummyBC).vec.getD U 0).prod).sum
  thr val e v || allCombos (combo.map (·.qs)) fun qc =>
    frameOK MC P g a (fun s => (combo.getD s dummyBC).k) (fun s => (qc.getD (a s) []).getD s 0)

/-- The closure check of a pattern for compiled members `MC`. -/
def checkPatC (MC : List MemC) (P : Pat) (g : ℕ) (thr : ℕ → ℕ → ℕ → Bool) (klo khi : ℕ) : Bool :=
  let gl := glTerms P
  let cds := P.cdegSum
  P.wf && (rgfs P.m).all fun aL =>
    let a := fun s => aL.getD s 0
    let reps := (List.range P.m).filter fun s => a s == s
    allCombos (choices MC P a klo khi) (comboOK MC P g thr cds gl a reps)

/-- **The closure check of a pattern** (members `MS`, girth `g`, threshold test `thr`; the first
block restricted to members `klo ≤ k < khi`). -/
def checkPat (MS : List Mem) (P : Pat) (g : ℕ) (thr : ℕ → ℕ → ℕ → Bool) (klo khi : ℕ) : Bool :=
  checkPatC (MS.map compile) P g thr klo khi

/-! ### Thresholds -/

/-- Theorem B: `2·pm³ ≤ 2^k`, i.e. `φ ≤ α^{−1}`. -/
def thrB (val e v : ℕ) : Bool := decide (2 * val ^ 3 ≤ 2 ^ (e - v / 2))

/-- Theorem B\*: `4·pm³ ≤ 2^k`, i.e. `φ ≤ α^{−2}`. -/
def thrBStar (val e v : ℕ) : Bool := decide (4 * val ^ 3 ≤ 2 ^ (e - v / 2))

/-- Theorem D5: `10⁹·pm³ ≤ 529³·2^k`, i.e. `φ ≤ 0.529`. -/
def thrD5 (val e v : ℕ) : Bool := decide (10 ^ 9 * val ^ 3 ≤ 529 ^ 3 * 2 ^ (e - v / 2))

/-- Member data for a compiled member: `pm³ ≤ 2^k`. -/
def memberOKC (C : MemC) : Bool :=
  decide ((C.T.getD (2 ^ C.M.n - 1) 0) ^ 3 ≤ 2 ^ (C.ds / 2 - C.M.n / 2))

/-- Member data: `pm³ ≤ 2^k`, i.e. `φ ≤ 1`. -/
def memberOK (M : Mem) : Bool := memberOKC (compile M)

/-- **All checks of a closure file**, sharing the compiled members: the member data (if `mem`) and
the jobs `(pattern, klo, khi)`. -/
def checkJobs (MS : List Mem) (g : ℕ) (thr : ℕ → ℕ → ℕ → Bool) (mem : Bool)
    (jobs : List (Pat × ℕ × ℕ)) : Bool :=
  let MC := MS.map compile
  (!mem || MC.all memberOKC) && jobs.all fun j => checkPatC MC j.1 g thr j.2.1 j.2.2

end Cl

end Eppstein
