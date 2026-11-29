import OMAStatements.S_oeis_a387171
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring


namespace A387171Model

/-- A rectangle has a bottom-left cell and positive side lengths, each at most n. -/
abbrev Placement (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)

def shape {n : ℕ} (p : Placement n) : ℕ × ℕ :=
  let w := p.2.1.val+1
  let h := p.2.2.val+1
  (min w h, max w h)

def fits {n : ℕ} (p : Placement n) : Prop :=
  p.1.1.val + (p.2.1.val+1) ≤ n ∧ p.1.2.val + (p.2.2.val+1) ≤ n

def covers {n : ℕ} (p : Placement n) (c : Fin n × Fin n) : Prop :=
  p.1.1 ≤ c.1 ∧ c.1.val < p.1.1.val + (p.2.1.val+1) ∧
  p.1.2 ≤ c.2 ∧ c.2.val < p.1.2.val + (p.2.2.val+1)

def shapeSet {n : ℕ} (p : Fin 4 → Placement n) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun i => shape (p i)

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter fun p : Fin 4 → Placement n =>
    (∀ i, fits (p i)) ∧ (shapeSet p).card = 4 ∧
      ∀ c : Fin n × Fin n, (Finset.univ.filter fun i => covers (p i) c).card = 1
  ).image shapeSet).card

abbrev Series := PowerSeries ℚ

noncomputable def generatingFunction : Series := PowerSeries.mk fun n => (a n : ℚ)

noncomputable def numerator : Series :=
  let x : Series := PowerSeries.X
  x^4 * (3 + 18*x + 47*x^2 + 86*x^3 + 105*x^4 + 107*x^5 +
    77*x^6 + 45*x^7 + 17*x^8 + 5*x^9)

noncomputable def denominator : Series :=
  let x : Series := PowerSeries.X
  (1-x)^4 * (1+x)^3 * (1+x^2) * (1+x+x^2)^2

def closedForm (n : ℕ) : ℚ :=
  let z : ℚ := n
  (-5 : ℚ) + 1421*z/144 - 35*z^2/6 + 139*z^3/144 - ((n/4 : ℕ) : ℚ)/4
    + (-1 + 2*z/3)*((n/3 : ℕ) : ℚ)
    + (-27/8 + 29*z/8 - 3*z^2/4)*((n/2 : ℕ) : ℚ)
    - (((n+1)/4 : ℕ) : ℚ)/4 + (-2/3 + z/3)*(((n+1)/3 : ℕ) : ℚ)

end A387171Model


namespace A387171

open A387171Model

def left {n : ℕ} (p : Placement n) : ℕ := p.1.1.val
def bottom {n : ℕ} (p : Placement n) : ℕ := p.1.2.val
def right {n : ℕ} (p : Placement n) : ℕ := left p + p.2.1.val+1
def top {n : ℕ} (p : Placement n) : ℕ := bottom p + p.2.2.val+1

def ExactCover {n : ℕ} (p : Fin 4 → Placement n) : Prop :=
  ∀ c : Fin n × Fin n, ∃! i, covers (p i) c

theorem right_is_left_or_boundary {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    right (p i) = n ∨ ∃ j, left (p j) = right (p i) := by
  have bound : right (p i) ≤ n := by simpa [right, left, Nat.add_assoc] using (hf i).1
  by_cases eq : right (p i) = n
  · exact Or.inl eq
  have inside : right (p i) < n := lt_of_le_of_ne bound eq
  let c : Fin n × Fin n := (⟨right (p i), inside⟩, (p i).1.2)
  obtain ⟨j, cj, unique⟩ := hc c
  have lj : left (p j) ≤ right (p i) := cj.1
  apply Or.inr
  refine ⟨j, le_antisymm lj ?_⟩
  by_contra! earlier
  have previous : right (p i)-1 < n := by omega
  let d : Fin n × Fin n := (⟨right (p i)-1, previous⟩, (p i).1.2)
  have coversI : covers (p i) d := by
    unfold covers
    change left (p i) ≤ right (p i)-1 ∧ right (p i)-1 < left (p i)+(p i).2.1.val+1 ∧
      bottom (p i) ≤ bottom (p i) ∧ bottom (p i) < bottom (p i)+((p i).2.2.val+1)
    unfold right
    omega
  have coversJ : covers (p j) d := by
    obtain ⟨_, cr, cb, ct⟩ := cj
    change right (p i) < left (p j)+((p j).2.1.val+1) at cr
    refine ⟨?_, ?_, cb, ct⟩
    · change left (p j) ≤ right (p i)-1
      omega
    · change right (p i)-1 < left (p j)+((p j).2.1.val+1)
      omega
  obtain ⟨k, _, same⟩ := hc d
  have ident : j = i := (same j coversJ).trans (same i coversI).symm
  subst j
  have impossible : right (p i) < left (p i)+((p i).2.1.val+1) := cj.2.1
  unfold right at impossible
  omega

theorem exactCover_iff_card {n : ℕ} (p : Fin 4 → Placement n) :
    ExactCover p ↔ ∀ c : Fin n × Fin n,
      letI := Classical.propDecidable
      (Finset.univ.filter fun i => covers (p i) c).card = 1 := by
  classical
  constructor
  · intro hc c
    obtain ⟨i, hi, unique⟩ := hc c
    suffices (Finset.univ.filter fun j => covers (p j) c) = {i} by
      rw [this, Finset.card_singleton]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨unique j, fun eq => eq ▸ hi⟩
  · intro hc c
    obtain ⟨i, eq⟩ := Finset.card_eq_one.mp (hc c)
    have mem (j : Fin 4) : covers (p j) c ↔ j = i := by
      calc
        covers (p j) c ↔ j ∈ Finset.univ.filter (fun k => covers (p k) c) := by simp
        _ ↔ j = i := by rw [eq, Finset.mem_singleton]
    exact ⟨i, (mem i).mpr rfl, fun j hj => (mem j).mp hj⟩

def transpose {n : ℕ} (p : Placement n) : Placement n :=
  ((p.1.2, p.1.1), (p.2.2, p.2.1))

theorem top_is_bottom_or_boundary {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    top (p i) = n ∨ ∃ j, bottom (p j) = top (p i) := by
  apply right_is_left_or_boundary (p := fun k => transpose (p k))
  · intro k
    exact ⟨(hf k).2, (hf k).1⟩
  · intro c
    have same (j : Fin 4) : covers (transpose (p j)) c ↔ covers (p j) (c.2, c.1) := by
      simp only [covers, transpose]
      tauto
    obtain ⟨k, hk, unique⟩ := hc (c.2, c.1)
    exact ⟨k, (same k).mpr hk, fun j hj => unique j ((same j).mp hj)⟩

def xEdges {n : ℕ} (p : Fin 4 → Placement n) : Finset ℕ :=
  insert n (Finset.univ.image fun i => left (p i))

def yEdges {n : ℕ} (p : Fin 4 → Placement n) : Finset ℕ :=
  insert n (Finset.univ.image fun i => bottom (p i))

theorem xEdges_card {n : ℕ} (p : Fin 4 → Placement n) : (xEdges p).card ≤ 5 := by
  unfold xEdges
  have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin 4)))
    (f := fun i => left (p i))
  calc
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ 5 := by simpa using Nat.succ_le_succ h

theorem yEdges_card {n : ℕ} (p : Fin 4 → Placement n) : (yEdges p).card ≤ 5 :=
  xEdges_card (fun k => transpose (p k))

theorem right_mem_xEdges {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    right (p i) ∈ xEdges p := by
  simp only [xEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact right_is_left_or_boundary hf hc i

theorem top_mem_yEdges {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    top (p i) ∈ yEdges p := by
  simp only [yEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact top_is_bottom_or_boundary hf hc i

theorem left_mem_xEdges {n : ℕ} (p : Fin 4 → Placement n) (i : Fin 4) :
    left (p i) ∈ xEdges p :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem bottom_mem_yEdges {n : ℕ} (p : Fin 4 → Placement n) (i : Fin 4) :
    bottom (p i) ∈ yEdges p :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem xEdges_le {n : ℕ} {p : Fin 4 → Placement n} {x : ℕ} (hx : x ∈ xEdges p) :
    x ≤ n := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact le_rfl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (p i).1.1.isLt.le

theorem yEdges_le {n : ℕ} {p : Fin 4 → Placement n} {y : ℕ} (hy : y ∈ yEdges p) :
    y ≤ n :=
  xEdges_le (p := fun i => transpose (p i)) hy

theorem xEdges_zero {n : ℕ} {p : Fin 4 → Placement n} (hc : ExactCover p) :
    0 ∈ xEdges p := by
  have pos := (p 0).1.1.isLt
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨i, hi, _⟩ := hc (z, z)
  have zero : left (p i) = 0 := Nat.eq_zero_of_le_zero hi.1
  rw [← zero]
  exact left_mem_xEdges p i

theorem yEdges_zero {n : ℕ} {p : Fin 4 → Placement n} (hc : ExactCover p) :
    0 ∈ yEdges p := by
  have pos := (p 0).1.2.isLt
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨i, hi, _⟩ := hc (z, z)
  have zero : bottom (p i) = 0 := Nat.eq_zero_of_le_zero hi.2.2.1
  rw [← zero]
  exact bottom_mem_yEdges p i

def rank (s : Finset ℕ) : s ≃o Fin s.card :=
  (s.orderIsoOfFin rfl).symm

theorem covers_iff_rank {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) (c : Fin n × Fin n)
    (hx : c.1.val ∈ xEdges p) (hy : c.2.val ∈ yEdges p) :
    covers (p i) c ↔
      rank (xEdges p) ⟨left (p i), left_mem_xEdges p i⟩ ≤ rank (xEdges p) ⟨c.1.val, hx⟩ ∧
      rank (xEdges p) ⟨c.1.val, hx⟩ < rank (xEdges p) ⟨right (p i), right_mem_xEdges hf hc i⟩ ∧
      rank (yEdges p) ⟨bottom (p i), bottom_mem_yEdges p i⟩ ≤ rank (yEdges p) ⟨c.2.val, hy⟩ ∧
      rank (yEdges p) ⟨c.2.val, hy⟩ < rank (yEdges p) ⟨top (p i), top_mem_yEdges hf hc i⟩ := by
  simp only [OrderIso.le_iff_le, OrderIso.lt_iff_lt]
  rfl

theorem before_last_edge {s : Finset ℕ} {n : ℕ}
    (bound : ∀ x ∈ s, x ≤ n) (k : Fin s.card) (hk : k.val+1 < s.card) :
    ((rank s).symm k).val < n := by
  let next : Fin s.card := ⟨k.val+1, hk⟩
  have lt : k < next := by
    change k.val < k.val+1
    omega
  have step := (rank s).symm.strictMono lt
  exact lt_of_lt_of_le step (bound _ ((rank s).symm next).property)

def rankCovers {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4)
    (x : Fin (xEdges p).card) (y : Fin (yEdges p).card) : Prop :=
  rank (xEdges p) ⟨left (p i), left_mem_xEdges p i⟩ ≤ x ∧
  x < rank (xEdges p) ⟨right (p i), right_mem_xEdges hf hc i⟩ ∧
  rank (yEdges p) ⟨bottom (p i), bottom_mem_yEdges p i⟩ ≤ y ∧
  y < rank (yEdges p) ⟨top (p i), top_mem_yEdges hf hc i⟩

theorem rank_exactCover {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p)
    (x : Fin (xEdges p).card) (y : Fin (yEdges p).card)
    (hx : x.val+1 < (xEdges p).card) (hy : y.val+1 < (yEdges p).card) :
    ∃! i, rankCovers hf hc i x y := by
  let a := (rank (xEdges p)).symm x
  let b := (rank (yEdges p)).symm y
  let cell : Fin n × Fin n :=
    (⟨a.val, before_last_edge (fun _ => xEdges_le) x hx⟩,
      ⟨b.val, before_last_edge (fun _ => yEdges_le) y hy⟩)
  have equivalent (i : Fin 4) : covers (p i) cell ↔ rankCovers hf hc i x y := by
    have h := covers_iff_rank hf hc i cell a.property b.property
    simpa [cell, a, b, rankCovers] using h
  obtain ⟨i, good, unique⟩ := hc cell
  exact ⟨i, (equivalent i).mp good, fun j hj => unique j ((equivalent j).mpr hj)⟩


end A387171

namespace A387171

abbrev Cell := ℕ × ℕ

structure Rectangle where
  left : ℕ
  bottom : ℕ
  right : ℕ
  top : ℕ
  deriving DecidableEq

def Rectangle.fills (r : Rectangle) (c : Cell) : Bool :=
  decide (r.left ≤ c.1 ∧ c.1 < r.right ∧ r.bottom ≤ c.2 ∧ c.2 < r.top)

def board (w h : ℕ) : List Cell :=
  (List.range w).flatMap fun x => (List.range h).map fun y => (x, y)

def Rectangle.cells (r : Rectangle) : List Cell :=
  (board r.right r.top).filter r.fills

theorem mem_board (w h : ℕ) (c : Cell) : c ∈ board w h ↔ c.1 < w ∧ c.2 < h := by
  rcases c with ⟨x, y⟩
  simp [board, List.mem_flatMap, List.mem_map]

theorem Rectangle.mem_cells (r : Rectangle) (c : Cell) :
    c ∈ r.cells ↔ r.fills c = true := by
  rw [Rectangle.cells, List.mem_filter, mem_board]
  constructor
  · exact And.right
  · intro h
    have bounds := of_decide_eq_true h
    exact ⟨⟨bounds.2.1, bounds.2.2.2⟩, h⟩

def candidates (w h : ℕ) : List Rectangle :=
  (board w h).flatMap fun (x, y) =>
    (board w h).filterMap fun (r, t) =>
      if x ≤ r ∧ y ≤ t then some ⟨x, y, r+1, t+1⟩ else none

theorem mem_candidates (w h : ℕ) (r : Rectangle) :
    r ∈ candidates w h ↔ r.left < r.right ∧ r.right ≤ w ∧
      r.bottom < r.top ∧ r.top ≤ h := by
  constructor
  · intro mem
    obtain ⟨⟨x, y⟩, _, found⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨u, v⟩, edge, eq⟩ := List.mem_filterMap.mp found
    have bounds := (mem_board _ _ _).mp edge
    change (if x ≤ u ∧ y ≤ v then some (⟨x, y, u+1, v+1⟩ : Rectangle) else none) =
      some r at eq
    by_cases ordered : x ≤ u ∧ y ≤ v
    · rw [if_pos ordered] at eq
      have same := Option.some.inj eq
      subst r
      change u < w ∧ v < h at bounds
      change x < u+1 ∧ u+1 ≤ w ∧ y < v+1 ∧ v+1 ≤ h
      omega
    · simp [ordered] at eq
  · rintro ⟨xlt, xle, ylt, yle⟩
    apply List.mem_flatMap.mpr
    refine ⟨(r.left, r.bottom), (mem_board _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨(r.right-1, r.top-1), (mem_board _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    have xr : r.right-1+1 = r.right := by omega
    have yt : r.top-1+1 = r.top := by omega
    simp [show r.left ≤ r.right-1 by omega, show r.bottom ≤ r.top-1 by omega, xr, yt]

theorem candidate_nonempty (w h : ℕ) (r : Rectangle) (mem : r ∈ candidates w h) :
    r.cells ≠ [] := by
  obtain ⟨xlt, _, ylt, _⟩ := (mem_candidates w h r).mp mem
  have corner : (r.left, r.bottom) ∈ r.cells := by
    apply (Rectangle.mem_cells _ _).mpr
    exact decide_eq_true ⟨le_rfl, xlt, le_rfl, ylt⟩
  intro eq
  simp [eq] at corner

def enumerate (tiles : List Rectangle) : ℕ → List Cell → List (List Rectangle)
  | 0, cells => if cells.isEmpty then [[]] else []
  | _+1, [] => []
  | k+1, c :: cs => tiles.flatMap fun tile =>
      if tile.fills c && tile.cells.all (fun q => (c::cs).contains q) then
        (enumerate tiles k ((c::cs).filter fun q => !tile.fills q)).map (tile :: ·)
      else []

theorem enumerate_complete (tiles : List Rectangle) (k : ℕ) (cells : List Cell)
    (target : Finset Rectangle) (size : target.card = k)
    (nonempty : ∀ r ∈ tiles, r.cells ≠ [])
    (available : ∀ r ∈ target, r ∈ tiles)
    (contained : ∀ r ∈ target, ∀ c ∈ r.cells, c ∈ cells)
    (cover : ∀ c ∈ cells, ∃! r, r ∈ target ∧ r.fills c = true) :
    ∃ layout ∈ enumerate tiles k cells, layout.toFinset = target := by
  induction k generalizing target cells with
  | zero =>
    have empty := Finset.card_eq_zero.mp size
    subst target
    cases cells with
    | nil => exact ⟨[], by simp [enumerate], by simp⟩
    | cons c cs =>
      obtain ⟨r, hr, _⟩ := cover c (by simp)
      simpa using hr.1
  | succ k ih =>
    cases cells with
    | nil =>
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < target.card)
      obtain ⟨a, _, eq⟩ := List.exists_cons_of_ne_nil (nonempty r (available r hr))
      have mem : a ∈ r.cells := by rw [eq]; simp
      simpa using contained r hr a mem
    | cons c cs =>
      obtain ⟨r, ⟨hr, coversHead⟩, _⟩ := cover c (by simp)
      let rest := (c::cs).filter fun q => !r.fills q
      have erasedSize : (target.erase r).card = k := by
        have h := Finset.card_erase_add_one hr
        omega
      have inOriginal (a : Rectangle) (ha : a ∈ target.erase r) : a ∈ target :=
        Finset.mem_of_mem_erase ha
      have pass : (r.fills c && r.cells.all (fun q => (c::cs).contains q)) = true := by
        simp only [Bool.and_eq_true, coversHead, true_and, List.all_eq_true]
        exact fun q hq => List.contains_iff_mem.mpr (contained r hr q hq)
      have keep (a : Rectangle) (ha : a ∈ target.erase r) (q : Cell) (hq : q ∈ a.cells) :
          q ∈ rest := by
        have old := contained a (inOriginal a ha) q hq
        have good := (Rectangle.mem_cells a q).mp hq
        obtain ⟨t, _, unique⟩ := cover q old
        have notR : r.fills q = false := by
          by_contra! yes
          have eq : a = r := (unique a ⟨inOriginal a ha, good⟩).trans (unique r ⟨hr, by simpa using yes⟩).symm
          exact (Finset.mem_erase.mp ha).1 eq
        exact List.mem_filter.mpr ⟨old, by simp [notR]⟩
      have coverRest (q : Cell) (hq : q ∈ rest) :
          ∃! a, a ∈ target.erase r ∧ a.fills q = true := by
        obtain ⟨old, qNotR⟩ := List.mem_filter.mp hq
        obtain ⟨a, ha, unique⟩ := cover q old
        have different : a ≠ r := by
          intro eq
          subst a
          simp [ha.2] at qNotR
        exact ⟨a, ⟨Finset.mem_erase.mpr ⟨different, ha.1⟩, ha.2⟩,
          fun b hb => unique b ⟨inOriginal b hb.1, hb.2⟩⟩
      obtain ⟨tail, htail, eqtail⟩ := ih rest (target.erase r) erasedSize
        (fun a ha => available a (inOriginal a ha)) keep coverRest
      refine ⟨r::tail, ?_, ?_⟩
      · simp only [enumerate, List.mem_flatMap]
        exact ⟨r, available r hr, by rw [if_pos pass]; exact List.mem_map.mpr ⟨tail, htail, rfl⟩⟩
      · rw [List.toFinset_cons, eqtail, Finset.insert_erase hr]

def usesEveryEdge (w h : ℕ) (tiles : List Rectangle) : Bool :=
  (List.range w).all (fun x => tiles.any fun r => r.left == x) &&
  (List.range h).all (fun y => tiles.any fun r => r.bottom == y)

def compressedLayouts (w h : ℕ) : List (List Rectangle) :=
  (enumerate (candidates w h) 4 (board w h)).filter (usesEveryEdge w h)

theorem compressedLayouts_complete (w h : ℕ) (target : Finset Rectangle)
    (size : target.card = 4) (fits : ∀ r ∈ target, r ∈ candidates w h)
    (cover : ∀ c ∈ board w h, ∃! r, r ∈ target ∧ r.fills c = true)
    (startsX : ∀ x < w, ∃ r ∈ target, r.left = x)
    (startsY : ∀ y < h, ∃ r ∈ target, r.bottom = y) :
    ∃ layout ∈ compressedLayouts w h, layout.toFinset = target := by
  have contained (r : Rectangle) (hr : r ∈ target) (c : Cell) (hc : c ∈ r.cells) :
      c ∈ board w h := by
    obtain ⟨_, xr, _, yt⟩ := (mem_candidates w h r).mp (fits r hr)
    have bounds := of_decide_eq_true ((Rectangle.mem_cells r c).mp hc)
    exact (mem_board w h c).mpr ⟨bounds.2.1.trans_le xr, bounds.2.2.2.trans_le yt⟩
  obtain ⟨layout, mem, eq⟩ := enumerate_complete _ 4 _ target size
    (candidate_nonempty w h) fits contained cover
  refine ⟨layout, List.mem_filter.mpr ⟨mem, ?_⟩, eq⟩
  unfold usesEveryEdge
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply List.all_eq_true.mpr
  · intro x hx
    obtain ⟨r, hr, same⟩ := startsX x (List.mem_range.mp hx)
    have inLayout : r ∈ layout := by simpa [← eq] using hr
    exact List.any_eq_true.mpr ⟨r, inLayout, by simp [same]⟩
  · intro y hy
    obtain ⟨r, hr, same⟩ := startsY y (List.mem_range.mp hy)
    have inLayout : r ∈ layout := by simpa [← eq] using hr
    exact List.any_eq_true.mpr ⟨r, inLayout, by simp [same]⟩

def layoutTable : ℕ → ℕ → List (List Rectangle)
  | 1, 4 => [[⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 1, 3⟩, ⟨0, 3, 1, 4⟩]]
  | 2, 2 => [[⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 2⟩]]
  | 2, 3 => [[⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 1, 3⟩, ⟨1, 0, 2, 3⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 2, 3⟩, ⟨1, 0, 2, 2⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 3⟩, ⟨1, 0, 2, 2⟩, ⟨1, 2, 2, 3⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 2, 2⟩, ⟨0, 2, 2, 3⟩, ⟨1, 0, 2, 1⟩],
    [⟨0, 0, 1, 2⟩, ⟨0, 2, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 3⟩],
    [⟨0, 0, 1, 2⟩, ⟨0, 2, 2, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 2⟩],
    [⟨0, 0, 1, 3⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨1, 2, 2, 3⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 1, 3⟩, ⟨1, 1, 2, 3⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 2⟩, ⟨0, 2, 2, 3⟩, ⟨1, 1, 2, 2⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 3⟩, ⟨1, 1, 2, 2⟩, ⟨1, 2, 2, 3⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 2, 2⟩, ⟨0, 2, 1, 3⟩, ⟨1, 2, 2, 3⟩]]
  | 3, 2 => [[⟨0, 0, 1, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 0, 2, 2⟩, ⟨2, 0, 3, 2⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 2, 1⟩, ⟨2, 0, 3, 2⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 3, 1⟩, ⟨2, 1, 3, 2⟩],
    [⟨0, 0, 1, 1⟩, ⟨0, 1, 3, 2⟩, ⟨1, 0, 2, 1⟩, ⟨2, 0, 3, 1⟩],
    [⟨0, 0, 1, 2⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 2, 2⟩, ⟨2, 0, 3, 2⟩],
    [⟨0, 0, 1, 2⟩, ⟨1, 0, 2, 1⟩, ⟨1, 1, 3, 2⟩, ⟨2, 0, 3, 1⟩],
    [⟨0, 0, 1, 2⟩, ⟨1, 0, 2, 2⟩, ⟨2, 0, 3, 1⟩, ⟨2, 1, 3, 2⟩],
    [⟨0, 0, 1, 2⟩, ⟨1, 0, 3, 1⟩, ⟨1, 1, 2, 2⟩, ⟨2, 1, 3, 2⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 1, 2, 2⟩, ⟨2, 0, 3, 2⟩],
    [⟨0, 0, 2, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 1, 3, 2⟩, ⟨2, 0, 3, 1⟩],
    [⟨0, 0, 3, 1⟩, ⟨0, 1, 1, 2⟩, ⟨1, 1, 2, 2⟩, ⟨2, 1, 3, 2⟩]]
  | 4, 1 => [[⟨0, 0, 1, 1⟩, ⟨1, 0, 2, 1⟩, ⟨2, 0, 3, 1⟩, ⟨3, 0, 4, 1⟩]]
  | _, _ => []

set_option maxHeartbeats 0 in
private def table11 : compressedLayouts 1 1 = layoutTable 1 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table12 : compressedLayouts 1 2 = layoutTable 1 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table13 : compressedLayouts 1 3 = layoutTable 1 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table14 : compressedLayouts 1 4 = layoutTable 1 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table21 : compressedLayouts 2 1 = layoutTable 2 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table22 : compressedLayouts 2 2 = layoutTable 2 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table23 : compressedLayouts 2 3 = layoutTable 2 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table24 : compressedLayouts 2 4 = layoutTable 2 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table31 : compressedLayouts 3 1 = layoutTable 3 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table32 : compressedLayouts 3 2 = layoutTable 3 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table33 : compressedLayouts 3 3 = layoutTable 3 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table34 : compressedLayouts 3 4 = layoutTable 3 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table41 : compressedLayouts 4 1 = layoutTable 4 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table42 : compressedLayouts 4 2 = layoutTable 4 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table43 : compressedLayouts 4 3 = layoutTable 4 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private def table44 : compressedLayouts 4 4 = layoutTable 4 4 := by
  decide +kernel

theorem compressedLayouts_eq_table (w h : ℕ) (wpos : 0 < w) (hpos : 0 < h)
    (wb : w ≤ 4) (hb : h ≤ 4) : compressedLayouts w h = layoutTable w h := by
  interval_cases w <;> interval_cases h
  · exact table11
  · exact table12
  · exact table13
  · exact table14
  · exact table21
  · exact table22
  · exact table23
  · exact table24
  · exact table31
  · exact table32
  · exact table33
  · exact table34
  · exact table41
  · exact table42
  · exact table43
  · exact table44

theorem layout_count :
    ((board 4 4).map fun (w, h) => (compressedLayouts (w+1) (h+1)).length).sum = 25 := by
  simp only [board, show List.range 4 = [0, 1, 2, 3] by decide,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.sum_cons, List.sum_nil, Nat.reduceAdd,
    table11, table12, table13, table14,
    table21, table22, table23, table24,
    table31, table32, table33, table34,
    table41, table42, table43, table44]
  decide +kernel


end A387171

namespace A387171

open A387171Model

def rankRectangle {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) : Rectangle :=
  ⟨(rank (xEdges p) ⟨left (p i), left_mem_xEdges p i⟩).val,
    (rank (yEdges p) ⟨bottom (p i), bottom_mem_yEdges p i⟩).val,
    (rank (xEdges p) ⟨right (p i), right_mem_xEdges hf hc i⟩).val,
    (rank (yEdges p) ⟨top (p i), top_mem_yEdges hf hc i⟩).val⟩

theorem rankRectangle_candidate {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) (i : Fin 4) :
    rankRectangle hf hc i ∈ candidates ((xEdges p).card-1) ((yEdges p).card-1) := by
  apply (mem_candidates _ _ _).mpr
  have xr := (rank (xEdges p) ⟨right (p i), right_mem_xEdges hf hc i⟩).isLt
  have yt := (rank (yEdges p) ⟨top (p i), top_mem_yEdges hf hc i⟩).isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (rank (xEdges p)).strictMono
    change left (p i) < right (p i)
    unfold right
    omega
  · simpa [rankRectangle] using Nat.le_sub_one_of_lt xr
  · apply (rank (yEdges p)).strictMono
    change bottom (p i) < top (p i)
    unfold top
    omega
  · simpa [rankRectangle] using Nat.le_sub_one_of_lt yt

theorem rankRectangle_unique {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p)
    (c : Cell) (inBoard : c ∈ board ((xEdges p).card-1) ((yEdges p).card-1)) :
    ∃! i, (rankRectangle hf hc i).fills c = true := by
  obtain ⟨hx, hy⟩ := (mem_board _ _ _).mp inBoard
  let x : Fin (xEdges p).card := ⟨c.1, by omega⟩
  let y : Fin (yEdges p).card := ⟨c.2, by omega⟩
  obtain ⟨i, fills, unique⟩ := rank_exactCover hf hc x y
    (by dsimp [x]; omega) (by dsimp [y]; omega)
  refine ⟨i, decide_eq_true fills, ?_⟩
  intro j hj
  have test : (rankRectangle hf hc j).fills c = true := hj
  have passes : (rankRectangle hf hc j).left ≤ c.1 ∧ c.1 < (rankRectangle hf hc j).right ∧
      (rankRectangle hf hc j).bottom ≤ c.2 ∧ c.2 < (rankRectangle hf hc j).top :=
    of_decide_eq_true test
  exact unique j passes

theorem rankRectangle_injective {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) :
    Function.Injective (rankRectangle hf hc) := by
  intro i j eq
  let r := rankRectangle hf hc i
  obtain ⟨xl, xr, yb, yt⟩ := (mem_candidates _ _ r).mp (rankRectangle_candidate hf hc i)
  let c : Cell := (r.left, r.bottom)
  have member : c ∈ board ((xEdges p).card-1) ((yEdges p).card-1) :=
    (mem_board _ _ _).mpr ⟨xl.trans_le xr, yb.trans_le yt⟩
  have coversI : (rankRectangle hf hc i).fills c = true := by
    change r.fills c = true
    exact decide_eq_true ⟨le_rfl, xl, le_rfl, yb⟩
  obtain ⟨k, _, equal⟩ := rankRectangle_unique hf hc c member
  have coversJ : (rankRectangle hf hc j).fills c = true := by rw [← eq]; exact coversI
  exact (equal i coversI).trans (equal j coversJ).symm

theorem valid_tiling_in_layouts {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) :
    ∃ layout ∈ compressedLayouts ((xEdges p).card-1) ((yEdges p).card-1),
      layout.toFinset = Finset.univ.image (rankRectangle hf hc) := by
  let rect := rankRectangle hf hc
  have memRect (i : Fin 4) : rect i ∈ Finset.univ.image rect :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  apply compressedLayouts_complete
  · rw [Finset.card_image_of_injective _ (rankRectangle_injective hf hc)]
    simp
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact rankRectangle_candidate hf hc i
  · intro c hc'
    obtain ⟨i, good, unique⟩ := rankRectangle_unique hf hc c hc'
    refine ⟨rect i, ⟨memRect i, good⟩, ?_⟩
    rintro r ⟨mem, fill⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
    exact congrArg rect (unique j fill)
  · intro x hx
    let idx : Fin (xEdges p).card := ⟨x, by omega⟩
    let edge := (rank (xEdges p)).symm idx
    have interior := before_last_edge (fun _ => xEdges_le) idx (by dsimp [idx]; omega)
    rcases Finset.mem_insert.mp edge.property with eq | mem
    · exact (ne_of_lt interior eq).elim
    · obtain ⟨i, _, same⟩ := Finset.mem_image.mp mem
      have ordered : rank (xEdges p) ⟨left (p i), left_mem_xEdges p i⟩ = idx := by
        rw [← (rank (xEdges p)).apply_symm_apply idx]
        congr 1
        exact Subtype.ext same
      exact ⟨rect i, memRect i, congrArg Fin.val ordered⟩
  · intro y hy
    let idx : Fin (yEdges p).card := ⟨y, by omega⟩
    let edge := (rank (yEdges p)).symm idx
    have interior := before_last_edge (fun _ => yEdges_le) idx (by dsimp [idx]; omega)
    rcases Finset.mem_insert.mp edge.property with eq | mem
    · exact (ne_of_lt interior eq).elim
    · obtain ⟨i, _, same⟩ := Finset.mem_image.mp mem
      have ordered : rank (yEdges p) ⟨bottom (p i), bottom_mem_yEdges p i⟩ = idx := by
        rw [← (rank (yEdges p)).apply_symm_apply idx]
        congr 1
        exact Subtype.ext same
      exact ⟨rect i, memRect i, congrArg Fin.val ordered⟩


end A387171

namespace A387171

theorem enumerate_sound (tiles : List Rectangle) (k : ℕ) (cells : List Cell)
    {layout : List Rectangle} (member : layout ∈ enumerate tiles k cells) :
    layout.length = k ∧ (∀ r ∈ layout, r ∈ tiles) ∧
      ∀ c : Cell, layout.countP (fun r => r.fills c) = if c ∈ cells then 1 else 0 := by
  induction k generalizing cells layout with
  | zero =>
    cases cells with
    | nil =>
      have eq : layout = [] := by simpa [enumerate] using member
      subst layout
      simp
    | cons c cs =>
      simp [enumerate] at member
  | succ k ih =>
    cases cells with
    | nil => simp [enumerate] at member
    | cons c cs =>
      simp only [enumerate, List.mem_flatMap] at member
      obtain ⟨r, allowed, selected⟩ := member
      split at selected
      · rename_i pass
        obtain ⟨tail, mem, eq⟩ := List.mem_map.mp selected
        subst layout
        obtain ⟨size, good, count⟩ := ih _ mem
        refine ⟨by simp [size], ?_, ?_⟩
        · intro tile inLayout
          rcases List.mem_cons.mp inLayout with rfl | ht
          · exact allowed
          · exact good _ ht
        · intro q
          have coveredIn : r.fills q = true → q ∈ c::cs := by
            intro fills
            have inside := (Rectangle.mem_cells r q).mpr fills
            exact List.contains_iff_mem.mp
              (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 q inside)
          cases fills : r.fills q
          · simpa [List.countP_cons, fills, List.mem_filter] using count q
          · simp [fills, count, List.mem_filter, coveredIn fills]
      · simp at selected

theorem compressedLayout_sound (w h : ℕ) {layout : List Rectangle}
    (mem : layout ∈ compressedLayouts w h) :
    layout.length = 4 ∧ (∀ r ∈ layout, r ∈ candidates w h) ∧
      ∀ c ∈ board w h, layout.countP (fun r => r.fills c) = 1 := by
  have found := (List.mem_filter.mp mem).1
  obtain ⟨size, bounds, cover⟩ := enumerate_sound _ _ _ found
  exact ⟨size, bounds, fun c hc => by simp [cover, hc]⟩


end A387171

namespace A387171

open A387171Model

structure Axis (n segments : ℕ) where
  cut : ℕ → ℕ
  first : cut 0 = 0
  last : cut segments = n
  increasing : ∀ i j, i < j → j ≤ segments → cut i < cut j

theorem Axis.cut_le {n w : ℕ} (axis : Axis n w) {i j : ℕ} (ordered : i ≤ j)
    (bound : j ≤ w) : axis.cut i ≤ axis.cut j := by
  rcases ordered.lt_or_eq with h | rfl
  · exact (axis.increasing i j h bound).le
  · exact le_rfl

theorem Axis.findInterval {n w : ℕ} (axis : Axis n w) (c : ℕ) (bound : c < n) :
    ∃ i < w, axis.cut i ≤ c ∧ c < axis.cut (i+1) := by
  have found : ∃ j, j ≤ w ∧ c < axis.cut j := ⟨w, le_rfl, by rwa [axis.last]⟩
  let j := Nat.find found
  have hj : j ≤ w ∧ c < axis.cut j := Nat.find_spec found
  have pos : 0 < j := by
    by_contra! zero
    have eq : j = 0 := by omega
    rw [eq, axis.first] at hj
    omega
  have prev : ¬ (j-1 ≤ w ∧ c < axis.cut (j-1)) :=
    Nat.find_min found (show j-1 < j by omega)
  refine ⟨j-1, by omega, ?_, ?_⟩
  · by_contra! h
    exact prev ⟨by omega, h⟩
  · rw [show j-1+1 = j by omega]
    exact hj.2

theorem Axis.interval_iff {n w : ℕ} (axis : Axis n w) (i c l r : ℕ)
    (hi : i < w) (lo : axis.cut i ≤ c) (hi' : c < axis.cut (i+1))
    (hl : l ≤ w) (hr : r ≤ w) :
    (axis.cut l ≤ c ∧ c < axis.cut r) ↔ l ≤ i ∧ i < r := by
  constructor
  · rintro ⟨lc, cr⟩
    constructor
    · by_contra! early
      exact (not_le_of_gt hi') ((axis.cut_le (show i+1 ≤ l by omega) hl).trans lc)
    · by_contra! late
      exact (not_lt_of_ge ((axis.cut_le late hi.le).trans lo)) cr
  · rintro ⟨li, ir⟩
    exact ⟨(axis.cut_le li hi.le).trans lo,
      hi'.trans_le (axis.cut_le (show i+1 ≤ r by omega) hr)⟩

def stretchRectangle {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) : Rectangle :=
  ⟨xs.cut r.left, ys.cut r.bottom, xs.cut r.right, ys.cut r.top⟩

theorem stretchRectangle_fills {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (allowed : r ∈ candidates w h)
    (x y i j : ℕ) (hi : i < w) (hj : j < h)
    (xl : xs.cut i ≤ x) (xr : x < xs.cut (i+1))
    (yb : ys.cut j ≤ y) (yt : y < ys.cut (j+1)) :
    (stretchRectangle xs ys r).fills (x, y) = r.fills (i, j) := by
  obtain ⟨lr, rw, bt, th⟩ := (mem_candidates w h r).mp allowed
  unfold Rectangle.fills stretchRectangle
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  simpa only [and_assoc] using and_congr
    (xs.interval_iff i x r.left r.right hi xl xr (lr.le.trans rw) rw)
    (ys.interval_iff j y r.bottom r.top hj yb yt (bt.le.trans th) th)

theorem stretch_count {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    {layout : List Rectangle} (layoutMem : layout ∈ compressedLayouts w h)
    (x y : ℕ) (hx : x < n) (hy : y < n) :
    layout.countP (fun r => (stretchRectangle xs ys r).fills (x, y)) = 1 := by
  obtain ⟨_, fits, cover⟩ := compressedLayout_sound w h layoutMem
  obtain ⟨i, hi, xl, xr⟩ := xs.findInterval x hx
  obtain ⟨j, hj, yb, yt⟩ := ys.findInterval y hy
  have eq : layout.countP (fun r => (stretchRectangle xs ys r).fills (x, y)) =
      layout.countP (fun r => r.fills (i, j)) := by
    apply List.countP_congr
    intro r hr
    rw [stretchRectangle_fills xs ys r (fits r hr) x y i j hi hj xl xr yb yt]
  exact eq.trans (cover _ ((mem_board _ _ _).mpr ⟨hi, hj⟩))

theorem stretchRectangle_allowed {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (allowed : r ∈ candidates w h) :
    stretchRectangle xs ys r ∈ candidates n n := by
  obtain ⟨lr, rw, bt, th⟩ := (mem_candidates w h r).mp allowed
  apply (mem_candidates n n _).mpr
  refine ⟨xs.increasing _ _ lr rw, ?_, ys.increasing _ _ bt th, ?_⟩
  · simpa [stretchRectangle, xs.last] using xs.cut_le rw (le_refl w)
  · simpa [stretchRectangle, ys.last] using ys.cut_le th (le_refl h)

def toPlacement {n : ℕ} (r : Rectangle) (allowed : r ∈ candidates n n) : Placement n :=
  have bounds := (mem_candidates n n r).mp allowed
  ((⟨r.left, bounds.1.trans_le bounds.2.1⟩,
    ⟨r.bottom, bounds.2.2.1.trans_le bounds.2.2.2⟩),
    (⟨r.right-r.left-1, by omega⟩, ⟨r.top-r.bottom-1, by omega⟩))

def Rectangle.dimensions (r : Rectangle) : ℕ × ℕ :=
  (min (r.right-r.left) (r.top-r.bottom), max (r.right-r.left) (r.top-r.bottom))

theorem toPlacement_specs {n : ℕ} (r : Rectangle) (valid : r ∈ candidates n n) :
    fits (toPlacement r valid) ∧ shape (toPlacement r valid) = r.dimensions ∧
      ∀ c : Fin n × Fin n, covers (toPlacement r valid) c ↔ r.fills (c.1.val, c.2.val) = true := by
  obtain ⟨lr, rn, bt, tn⟩ := (mem_candidates n n r).mp valid
  have dx : r.right-r.left-1+1 = r.right-r.left := by omega
  have dy : r.top-r.bottom-1+1 = r.top-r.bottom := by omega
  have xr : r.left+(r.right-r.left) = r.right := by omega
  have yt : r.bottom+(r.top-r.bottom) = r.top := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [fits, toPlacement, dx, dy, xr, yt] using And.intro rn tn
  · simp [shape, Rectangle.dimensions, toPlacement, dx, dy]
  · intro c
    simp [covers, Rectangle.fills, toPlacement, dx, dy, xr, yt, Fin.le_def]

theorem card_filter_list_indices {α : Type*} (items : List α) (test : α → Bool) :
    ((Finset.univ : Finset (Fin items.length)).filter
      (fun i => test items[i] = true)).card = items.countP test := by
  conv_rhs => rw [← List.map_getElem_finRange items, List.countP_map]
  have indices : (List.finRange items.length).toFinset =
      (Finset.univ : Finset (Fin items.length)) := by
    ext i
    simp
  rw [← indices, ← List.toFinset_filter, List.toFinset_card_of_nodup
    ((List.nodup_finRange _).filter _), List.countP_eq_length_filter]
  rfl

theorem card_filter_cast {a b : ℕ} (eq : a = b) (pred : Fin b → Prop)
    [DecidablePred pred] :
    ((Finset.univ : Finset (Fin a)).filter (fun i => pred (Fin.cast eq i))).card =
      ((Finset.univ : Finset (Fin b)).filter pred).card := by
  subst b
  rfl

theorem stretch_placements {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    {layout : List Rectangle} (member : layout ∈ compressedLayouts w h) :
    ∃ p : Fin 4 → Placement n, (∀ i, fits (p i)) ∧ ExactCover p ∧
      shapeSet p = (layout.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  obtain ⟨size, allowed, _⟩ := compressedLayout_sound w h member
  let rect (i : Fin layout.length) := stretchRectangle xs ys layout[i]
  have valid (i : Fin layout.length) : rect i ∈ candidates n n :=
    stretchRectangle_allowed xs ys _ (allowed _ (List.getElem_mem i.isLt))
  let place (i : Fin layout.length) := toPlacement (rect i) (valid i)
  let p (i : Fin 4) := place (Fin.cast size.symm i)
  have spec (i : Fin layout.length) := toPlacement_specs (rect i) (valid i)
  refine ⟨p, fun i => (spec (Fin.cast size.symm i)).1, ?_, ?_⟩
  · apply (exactCover_iff_card p).mpr
    intro c
    classical
    have pred (i : Fin 4) : covers (p i) c ↔
        (rect (Fin.cast size.symm i)).fills (c.1.val, c.2.val) = true :=
      (spec (Fin.cast size.symm i)).2.2 c
    calc
      _ = (Finset.univ.filter fun i : Fin 4 =>
          (rect (Fin.cast size.symm i)).fills (c.1.val, c.2.val) = true).card := by
            congr 1
            ext i
            simp [pred]
      _ = (Finset.univ.filter fun i : Fin layout.length =>
          (rect i).fills (c.1.val, c.2.val) = true).card := card_filter_cast size.symm (fun i => (rect i).fills (c.1.val, c.2.val) = true)
      _ = layout.countP (fun r => (stretchRectangle xs ys r).fills (c.1.val, c.2.val)) :=
        card_filter_list_indices layout (fun r => (stretchRectangle xs ys r).fills (c.1.val, c.2.val))
      _ = 1 := stretch_count xs ys member c.1.val c.2.val c.1.isLt c.2.isLt
  · ext pair
    simp only [shapeSet, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, hi⟩
      let j := Fin.cast size.symm i
      exact ⟨layout[j], List.getElem_mem j.isLt, (spec j).2.1.symm.trans hi⟩
    · rintro ⟨r, mem, eq⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
      let idx : Fin layout.length := ⟨j, hj⟩
      refine ⟨Fin.cast size idx, ?_⟩
      have h := (spec idx).2.1
      simpa [p, idx] using h.trans eq


end A387171

namespace A387171

def representatives : List (ℕ × ℕ × List Rectangle) :=
  [(1, 4, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨0,2,1,3⟩, ⟨0,3,1,4⟩]),
   (2, 3, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨0,2,1,3⟩, ⟨1,0,2,3⟩]),
   (2, 3, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨0,2,2,3⟩, ⟨1,0,2,2⟩]),
   (2, 2, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨1,0,2,1⟩, ⟨1,1,2,2⟩]),
   (3, 2, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨1,0,2,2⟩, ⟨2,0,3,2⟩]),
   (2, 3, [⟨0,0,1,1⟩, ⟨0,1,1,3⟩, ⟨1,0,2,2⟩, ⟨1,2,2,3⟩]),
   (3, 2, [⟨0,0,1,2⟩, ⟨1,0,2,1⟩, ⟨1,1,2,2⟩, ⟨2,0,3,2⟩])]

def reflectX (w : ℕ) (r : Rectangle) : Rectangle :=
  ⟨w-r.right, r.bottom, w-r.left, r.top⟩

def reflectY (h : ℕ) (r : Rectangle) : Rectangle :=
  ⟨r.left, h-r.top, r.right, h-r.bottom⟩

def swapAxes (r : Rectangle) : Rectangle :=
  ⟨r.bottom, r.left, r.top, r.right⟩

def variant (w h : ℕ) (layout : List Rectangle) (flipX flipY swap : Bool) :
    ℕ × ℕ × List Rectangle :=
  let reflected := layout.map fun r =>
    let r' := if flipX then reflectX w r else r
    if flipY then reflectY h r' else r'
  if swap then (h, w, reflected.map swapAxes) else (w, h, reflected)

def contained (a b : List Rectangle) : Bool :=
  a.all fun r => b.contains r

def sameRectangles (a b : List Rectangle) : Bool := contained a b && contained b a

theorem sameRectangles_iff (a b : List Rectangle) :
    sameRectangles a b = true ↔ a.toFinset = b.toFinset := by
  simp only [sameRectangles, contained, Bool.and_eq_true_iff, List.all_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨ab, ba⟩
    ext r
    simpa using Iff.intro (ab r) (ba r)
  · intro eq
    have same (r : Rectangle) : r ∈ a ↔ r ∈ b := by
      rw [← List.mem_toFinset, eq, List.mem_toFinset]
    exact ⟨fun r => (same r).mp, fun r => (same r).mpr⟩

def bitChoices : List Bool := [false, true]

def symmetryVariants : List (ℕ × ℕ × List Rectangle) :=
  representatives.flatMap fun (w, h, layout) =>
    bitChoices.flatMap fun flipX =>
    bitChoices.flatMap fun flipY =>
    bitChoices.map fun swap => variant w h layout flipX flipY swap

def represented (w h : ℕ) (layout : List Rectangle) : Bool :=
  symmetryVariants.any fun (rw, rh, v) => (rw == w) && (rh == h) && sameRectangles v layout

set_option maxHeartbeats 0 in
private theorem table_represented :
    (board 4 4).all (fun (w, h) => (layoutTable (w+1) (h+1)).all (represented (w+1) (h+1))) =
      true := by decide +kernel

theorem layout_represented (w h : ℕ) (wpos : 0 < w) (hpos : 0 < h)
    (wb : w ≤ 4) (hb : h ≤ 4) {layout : List Rectangle}
    (mem : layout ∈ compressedLayouts w h) :
    ∃ rep ∈ representatives, ∃ flipX flipY swap : Bool,
      let v := variant rep.1 rep.2.1 rep.2.2 flipX flipY swap
      v.1 = w ∧ v.2.1 = h ∧ v.2.2.toFinset = layout.toFinset := by
  rw [compressedLayouts_eq_table w h wpos hpos wb hb] at mem
  have inside : (w-1, h-1) ∈ board 4 4 := (mem_board _ _ _).mpr ⟨by omega, by omega⟩
  have checked := List.all_eq_true.mp table_represented _ inside
  change (layoutTable (w-1+1) (h-1+1)).all (represented (w-1+1) (h-1+1)) = true at checked
  rw [show w-1+1 = w by omega, show h-1+1 = h by omega] at checked
  obtain ⟨⟨rw, rh, v⟩, origin, valid⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp checked layout mem)
  simp only [Bool.and_eq_true_iff, beq_iff_eq, sameRectangles_iff] at valid
  obtain ⟨⟨a, b, rep⟩, member, intermediate⟩ := List.mem_flatMap.mp origin
  obtain ⟨x, _, intermediate⟩ := List.mem_flatMap.mp intermediate
  obtain ⟨y, _, intermediate⟩ := List.mem_flatMap.mp intermediate
  obtain ⟨s, _, eq⟩ := List.mem_map.mp intermediate
  exact ⟨(a, b, rep), member, x, y, s, by rw [eq]; exact ⟨valid.1.1, valid.1.2, valid.2⟩⟩

def Axis.reverse {n w : ℕ} (axis : Axis n w) : Axis n w where
  cut i := n - axis.cut (w-i)
  first := by simp [axis.last]
  last := by simp [axis.first]
  increasing i j lt bound := by
    have smaller : w-j < w-i := by omega
    have step := axis.increasing _ _ smaller (by omega)
    have within := axis.cut_le (show w-i ≤ w by omega) (le_refl w)
    rw [axis.last] at within
    omega

theorem reflectX_dimension {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (valid : r ∈ candidates w h) :
    (stretchRectangle xs ys (reflectX w r)).dimensions =
      (stretchRectangle xs.reverse ys r).dimensions := by
  obtain ⟨lr, rw, _, _⟩ := (mem_candidates w h r).mp valid
  have leftLe := xs.cut_le (show w-r.right ≤ w-r.left by omega) (show w-r.left ≤ w by omega)
  have rightLe := xs.cut_le (show w-r.left ≤ w by omega) (le_refl w)
  rw [xs.last] at rightLe
  have dx : xs.cut (w-r.left) - xs.cut (w-r.right) =
      (n-xs.cut (w-r.right)) - (n-xs.cut (w-r.left)) := by omega
  simp only [stretchRectangle, reflectX, Rectangle.dimensions, Axis.reverse]
  rw [dx]

theorem reflectY_dimension {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (valid : r ∈ candidates w h) :
    (stretchRectangle xs ys (reflectY h r)).dimensions =
      (stretchRectangle xs ys.reverse r).dimensions := by
  obtain ⟨_, _, bt, th⟩ := (mem_candidates w h r).mp valid
  have bottomLe := ys.cut_le (show h-r.top ≤ h-r.bottom by omega) (show h-r.bottom ≤ h by omega)
  have topLe := ys.cut_le (show h-r.bottom ≤ h by omega) (le_refl h)
  rw [ys.last] at topLe
  have dy : ys.cut (h-r.bottom) - ys.cut (h-r.top) =
      (n-ys.cut (h-r.top)) - (n-ys.cut (h-r.bottom)) := by omega
  simp only [stretchRectangle, reflectY, Rectangle.dimensions, Axis.reverse]
  rw [dy]

theorem swapAxes_dimension {n w h : ℕ} (xs : Axis n w) (ys : Axis n h) (r : Rectangle) :
    (stretchRectangle ys xs (swapAxes r)).dimensions = (stretchRectangle xs ys r).dimensions := by
  simp [stretchRectangle, swapAxes, Rectangle.dimensions, min_comm, max_comm]

theorem representative_candidates (rep : ℕ × ℕ × List Rectangle)
    (member : rep ∈ representatives) (r : Rectangle) (hr : r ∈ rep.2.2) :
    r ∈ candidates rep.1 rep.2.1 := by
  have checked : representatives.all (fun (w, h, layout) =>
      layout.all fun r => (candidates w h).contains r) = true := by decide +kernel
  exact List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked rep member) r hr)

theorem reflectX_candidate (w h : ℕ) (r : Rectangle) (mem : r ∈ candidates w h) :
    reflectX w r ∈ candidates w h := by
  obtain ⟨xl, xr, yb, yt⟩ := (mem_candidates w h r).mp mem
  apply (mem_candidates _ _ _).mpr
  exact ⟨by dsimp [reflectX]; omega, by dsimp [reflectX]; omega, yb, yt⟩

def Axis.oriented {n w : ℕ} (axis : Axis n w) (flip : Bool) : Axis n w :=
  if flip then axis.reverse else axis

theorem reflected_dimensions {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (mem : r ∈ candidates w h) (flipX flipY : Bool) :
    (stretchRectangle xs ys
      (let r' := if flipX then reflectX w r else r
       if flipY then reflectY h r' else r')).dimensions =
    (stretchRectangle (xs.oriented flipX) (ys.oriented flipY) r).dimensions := by
  cases flipX <;> cases flipY
  · rfl
  · exact reflectY_dimension xs ys r mem
  · exact reflectX_dimension xs ys r mem
  · exact (reflectY_dimension xs ys _ (reflectX_candidate w h r mem)).trans
      (reflectX_dimension xs ys.reverse r mem)

theorem variant_dimensions {n : ℕ} (rep : ℕ × ℕ × List Rectangle)
    (member : rep ∈ representatives) (flipX flipY swap : Bool)
    (xs : Axis n (variant rep.1 rep.2.1 rep.2.2 flipX flipY swap).1)
    (ys : Axis n (variant rep.1 rep.2.1 rep.2.2 flipX flipY swap).2.1) :
    ∃ (ax : Axis n rep.1) (ay : Axis n rep.2.1),
      ((variant rep.1 rep.2.1 rep.2.2 flipX flipY swap).2.2.map
        (fun r => (stretchRectangle xs ys r).dimensions)).toFinset =
        (rep.2.2.map fun r => (stretchRectangle ax ay r).dimensions).toFinset := by
  obtain ⟨w, h, layout⟩ := rep
  cases swap
  · change Axis n w at xs
    change Axis n h at ys
    refine ⟨xs.oriented flipX, ys.oriented flipY, ?_⟩
    congr 1
    simp only [variant, Bool.false_eq_true, if_false, List.map_map]
    apply List.map_congr_left
    intro r hr
    exact reflected_dimensions xs ys r
      (representative_candidates (w, h, layout) member r hr) flipX flipY
  · change Axis n h at xs
    change Axis n w at ys
    refine ⟨ys.oriented flipX, xs.oriented flipY, ?_⟩
    congr 1
    simp only [variant, if_true, List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply]
    rw [swapAxes_dimension ys xs]
    exact reflected_dimensions ys xs r
      (representative_candidates (w, h, layout) member r hr) flipX flipY

theorem representative_mem (rep : ℕ × ℕ × List Rectangle) (member : rep ∈ representatives) :
    rep.2.2 ∈ compressedLayouts rep.1 rep.2.1 := by
  have checked : representatives.all (fun (w, h, layout) =>
      decide (0 < w ∧ w ≤ 4 ∧ 0 < h ∧ h ≤ 4) && (layoutTable w h).contains layout) =
      true := by decide +kernel
  obtain ⟨allowed, named⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked rep member)
  have bounds := of_decide_eq_true allowed
  rw [compressedLayouts_eq_table _ _ bounds.1 bounds.2.2.1 bounds.2.1 bounds.2.2.2]
  exact List.contains_iff_mem.mp named


end A387171

namespace A387171

open A387171Model

def axisOfEdges (s : Finset ℕ) (n : ℕ) (zero : 0 ∈ s) (last : n ∈ s)
    (bound : ∀ x ∈ s, x ≤ n) : Axis n (s.card-1) := by
  have positive : 0 < s.card := Finset.card_pos.mpr ⟨0, zero⟩
  let cut (i : ℕ) := if hi : i < s.card then ((rank s).symm ⟨i, hi⟩).val else n
  have atRank (x : s) : cut (rank s x).val = x.val := by
    simp [cut, (rank s x).isLt]
  refine ⟨cut, ?_, ?_, ?_⟩
  · let first := rank s ⟨0, zero⟩
    have finZero : first.val = 0 := by
      by_contra! nz
      let k : Fin s.card := ⟨0, positive⟩
      have lt : k < first := by change 0 < first.val; omega
      have impossible := (rank s).symm.strictMono lt
      have zeroVal : ((rank s).symm first).val = 0 := by simp [first]
      have nonneg : 0 ≤ ((rank s).symm k).val := Nat.zero_le _
      change ((rank s).symm k).val < ((rank s).symm first).val at impossible
      omega
    simpa [finZero, first] using atRank ⟨0, zero⟩
  · let endRank := rank s ⟨n, last⟩
    have atEnd : endRank.val = s.card-1 := by
      have le := Nat.le_sub_one_of_lt endRank.isLt
      by_contra! different
      have before := before_last_edge bound endRank (by omega)
      have endValue : ((rank s).symm endRank).val = n := by simp [endRank]
      omega
    have eq := atRank ⟨n, last⟩
    change cut endRank.val = n at eq
    rwa [atEnd] at eq
  · intro i j lt hj
    have hi' : i < s.card := by omega
    have hj' : j < s.card := by omega
    simp only [cut, dif_pos hi', dif_pos hj']
    exact (rank s).symm.strictMono (show (⟨i, hi'⟩ : Fin s.card) < ⟨j, hj'⟩ from lt)

@[simp] theorem axisOfEdges_apply_rank (s : Finset ℕ) (n : ℕ) (zero : 0 ∈ s)
    (last : n ∈ s) (bound : ∀ x ∈ s, x ≤ n) (edge : s) :
    (axisOfEdges s n zero last bound).cut (rank s edge).val = edge.val := by
  simp [axisOfEdges, (rank s edge).isLt]

theorem valid_shapes_are_stretched {n : ℕ} {p : Fin 4 → Placement n}
    (hf : ∀ i, fits (p i)) (hc : ExactCover p) :
    ∃ w h : ℕ, w ≤ 4 ∧ h ≤ 4 ∧ ∃ (xs : Axis n w) (ys : Axis n h) (layout : List Rectangle),
      layout ∈ compressedLayouts w h ∧
      shapeSet p = (layout.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  let xs := axisOfEdges (xEdges p) n (xEdges_zero hc) (Finset.mem_insert_self _ _)
    (fun _ => xEdges_le)
  let ys := axisOfEdges (yEdges p) n (yEdges_zero hc) (Finset.mem_insert_self _ _)
    (fun _ => yEdges_le)
  obtain ⟨layout, member, setEq⟩ := valid_tiling_in_layouts hf hc
  refine ⟨_, _, by have := xEdges_card p; omega, by have := yEdges_card p; omega,
    xs, ys, layout, member, ?_⟩
  have dimension (i : Fin 4) :
      (stretchRectangle xs ys (rankRectangle hf hc i)).dimensions = shape (p i) := by
    have hx (e : xEdges p) : xs.cut (rank (xEdges p) e).val = e.val :=
      axisOfEdges_apply_rank _ _ _ _ _ e
    have hy (e : yEdges p) : ys.cut (rank (yEdges p) e).val = e.val :=
      axisOfEdges_apply_rank _ _ _ _ _ e
    simp only [stretchRectangle, rankRectangle, Rectangle.dimensions]
    rw [hx, hx, hy, hy]
    change (min (right (p i)-left (p i)) (top (p i)-bottom (p i)),
      max (right (p i)-left (p i)) (top (p i)-bottom (p i))) = shape (p i)
    have dx : right (p i)-left (p i) = (p i).2.1.val+1 := by unfold right; omega
    have dy : top (p i)-bottom (p i) = (p i).2.2.val+1 := by unfold top; omega
    simp [shape, dx, dy]
  ext pair
  simp only [shapeSet, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨rankRectangle hf hc i, ?_, dimension i⟩
    rw [← List.mem_toFinset, setEq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · rintro ⟨r, hr, eq⟩
    rw [← List.mem_toFinset, setEq] at hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i, (dimension i).symm.trans eq⟩

noncomputable def tilingShapeSets (n : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact (Finset.univ.filter fun p : Fin 4 → Placement n =>
    (∀ i, fits (p i)) ∧ (shapeSet p).card = 4 ∧
      ∀ c : Fin n × Fin n, (Finset.univ.filter fun i => covers (p i) c).card = 1
  ).image shapeSet

theorem a_eq_card (n : ℕ) : a n = (tilingShapeSets n).card := rfl

theorem mem_tilingShapeSets_iff {n : ℕ} {shapes : Finset (ℕ × ℕ)} :
    shapes ∈ tilingShapeSets n ↔ shapes.card = 4 ∧
      ∃ w h : ℕ, w ≤ 4 ∧ h ≤ 4 ∧ ∃ (xs : Axis n w) (ys : Axis n h) (layout : List Rectangle),
        layout ∈ compressedLayouts w h ∧
        shapes = (layout.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  classical
  simp only [tilingShapeSets, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨hf, distinct, cover⟩, rfl⟩
    exact ⟨distinct, valid_shapes_are_stretched hf ((exactCover_iff_card p).mpr cover)⟩
  · rintro ⟨distinct, w, h, _, _, xs, ys, layout, member, eq⟩
    obtain ⟨p, hf, cover, hshape⟩ := stretch_placements xs ys member
    have same := hshape.trans eq.symm
    exact ⟨p, ⟨hf, same ▸ distinct, (exactCover_iff_card p).mp cover⟩, same⟩

theorem mem_tilingShapeSets_representatives {n : ℕ} {shapes : Finset (ℕ × ℕ)} :
    shapes ∈ tilingShapeSets n ↔ shapes.card = 4 ∧
      ∃ rep ∈ representatives, ∃ (xs : Axis n rep.1) (ys : Axis n rep.2.1),
        shapes = (rep.2.2.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  rw [mem_tilingShapeSets_iff]
  constructor
  · rintro ⟨card, w, h, wb, hb, xs, ys, layout, mem, eq⟩
    have wp : 0 < w := by
      by_contra! no
      have zero : w = 0 := by omega
      subst w
      simp [compressedLayouts, board, enumerate] at mem
    have hp : 0 < h := by
      by_contra! no
      have zero : h = 0 := by omega
      subst h
      have empty : board w 0 = [] := by simp [board, List.flatMap_eq_nil_iff]
      simp [compressedLayouts, empty, enumerate] at mem
    obtain ⟨rep, hrep, flipX, flipY, swap, hw, hh, same⟩ :=
      layout_represented w h wp hp wb hb mem
    subst w
    subst h
    obtain ⟨ax, ay, dims⟩ := variant_dimensions rep hrep flipX flipY swap xs ys
    refine ⟨card, rep, hrep, ax, ay, eq.trans (Eq.trans ?_ dims)⟩
    ext shape
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, ?_, rfl⟩
      rw [← List.mem_toFinset, same, List.mem_toFinset]
      exact hr
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, ?_, rfl⟩
      rw [← List.mem_toFinset, ← same, List.mem_toFinset]
      exact hr
  · rintro ⟨card, ⟨w, h, layout⟩, member, xs, ys, eq⟩
    have small : (w, h, layout) ∈ representatives → w ≤ 4 ∧ h ≤ 4 := by
      simp [representatives]
      grind
    obtain ⟨wb, hb⟩ := small member
    exact ⟨card, w, h, wb, hb, xs, ys, layout, representative_mem _ member, eq⟩


end A387171

namespace A387171

def normalized (x y : ℕ) : ℕ × ℕ := (min x y, max x y)

def fourShapes (a b c d : ℕ × ℕ) : Finset (ℕ × ℕ) := [a, b, c, d].toFinset

def Axis.ofList {n w : ℕ} (cuts : List ℕ) (size : cuts.length = w+1)
    (start : cuts[0]? = some 0) (finish : cuts[w]? = some n)
    (ordered : cuts.Pairwise (· < ·)) : Axis n w where
  cut i := cuts[i]?.getD 0
  first := by simp [start]
  last := by simp [finish]
  increasing i j lt bound := by
    have hj : j < cuts.length := by omega
    have hi : i < cuts.length := lt.trans hj
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.pairwise_iff_getElem.mp ordered i j hi hj lt

theorem Axis.interior {n w : ℕ} (axis : Axis n w) (i : ℕ) (pos : 0 < i) (inside : i < w) :
    0 < axis.cut i ∧ axis.cut i < n := by
  have lo := axis.increasing 0 i pos inside.le
  have hi := axis.increasing i w inside (le_refl w)
  simpa [axis.first, axis.last] using And.intro lo hi

theorem normalized_comm (a b : ℕ) : normalized a b = normalized b a := by
  simp [normalized, min_comm, max_comm]

theorem normalized_eq_iff (a b c d : ℕ) :
    normalized a b = normalized c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with ab | ba <;> rcases le_total c d with cd | dc <;>
    simp [normalized, *] <;> omega

def rawShapeSets (n : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  (∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ c < n ∧
    s = fourShapes (normalized n a) (normalized n (b-a))
      (normalized n (c-b)) (normalized n (n-c))) ∨
  (∃ h p q, 0 < h ∧ h < n ∧ 0 < p ∧ p < q ∧ q < n ∧
    s = fourShapes (normalized h p) (normalized h (q-p))
      (normalized h (n-q)) (normalized (n-h) n)) ∨
  (∃ a p h, 0 < a ∧ a < n ∧ 0 < p ∧ p < h ∧ h < n ∧
    s = fourShapes (normalized a p) (normalized a (h-p))
      (normalized n (n-h)) (normalized (n-a) h)) ∨
  (∃ a p q, 0 < a ∧ a < n ∧ 0 < p ∧ p ≤ q ∧ q < n ∧
    s = fourShapes (normalized a p) (normalized a (n-p))
      (normalized (n-a) q) (normalized (n-a) (n-q))) ∨
  (∃ a b p, 0 < a ∧ a < b ∧ b < n ∧ 0 < p ∧ p < n ∧
    s = fourShapes (normalized a p) (normalized a (n-p))
      (normalized (b-a) n) (normalized (n-b) n))


theorem representative_raw {n : ℕ} {s : Finset (ℕ × ℕ)}
    (rep : ℕ × ℕ × List Rectangle) (mem : rep ∈ representatives)
    (xs : Axis n rep.1) (ys : Axis n rep.2.1)
    (eq : s = (rep.2.2.map fun r => (stretchRectangle xs ys r).dimensions).toFinset) :
    rawShapeSets n s := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Or.inl
    refine ⟨ys.cut 1, ys.cut 2, ys.cut 3, (ys.interior 1 (by decide) (by decide)).1,
      ys.increasing 1 2 (by decide) (by decide), ys.increasing 2 3 (by decide) (by decide),
      (ys.interior 3 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inl ?_)
    refine ⟨xs.cut 1, ys.cut 1, ys.cut 2, (xs.interior 1 (by decide) (by decide)).1,
      (xs.interior 1 (by decide) (by decide)).2, (ys.interior 1 (by decide) (by decide)).1,
      ys.increasing 1 2 (by decide) (by decide), (ys.interior 2 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inl ?_))
    refine ⟨xs.cut 1, ys.cut 1, ys.cut 2, (xs.interior 1 (by decide) (by decide)).1,
      (xs.interior 1 (by decide) (by decide)).2, (ys.interior 1 (by decide) (by decide)).1,
      ys.increasing 1 2 (by decide) (by decide), (ys.interior 2 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    refine ⟨xs.cut 1, ys.cut 1, ys.cut 1, (xs.interior 1 (by decide) (by decide)).1,
      (xs.interior 1 (by decide) (by decide)).2, (ys.interior 1 (by decide) (by decide)).1,
      le_rfl, (ys.interior 1 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    refine ⟨xs.cut 1, xs.cut 2, ys.cut 1, (xs.interior 1 (by decide) (by decide)).1,
      xs.increasing 1 2 (by decide) (by decide), (xs.interior 2 (by decide) (by decide)).2,
      (ys.interior 1 (by decide) (by decide)).1, (ys.interior 1 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    refine ⟨xs.cut 1, ys.cut 1, ys.cut 2, (xs.interior 1 (by decide) (by decide)).1,
      (xs.interior 1 (by decide) (by decide)).2, (ys.interior 1 (by decide) (by decide)).1,
      (ys.increasing 1 2 (by decide) (by decide)).le, (ys.interior 2 (by decide) (by decide)).2, ?_⟩
    simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
      ys.first, ys.last] using eq
  · apply Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    have x1 := (xs.interior 1 (by decide) (by decide)).1
    have x12 := xs.increasing 1 2 (by decide) (by decide)
    refine ⟨xs.cut 2-xs.cut 1, xs.cut 2, ys.cut 1, by omega, by omega,
      (xs.interior 2 (by decide) (by decide)).2,
      (ys.interior 1 (by decide) (by decide)).1, (ys.interior 1 (by decide) (by decide)).2, ?_⟩
    have reorder : xs.cut 2-(xs.cut 2-xs.cut 1) = xs.cut 1 := by omega
    rw [reorder]
    have direct : s = fourShapes (normalized (xs.cut 1) n)
        (normalized (xs.cut 2-xs.cut 1) (ys.cut 1))
        (normalized (xs.cut 2-xs.cut 1) (n-ys.cut 1)) (normalized (n-xs.cut 2) n) := by
      simpa [stretchRectangle, Rectangle.dimensions, fourShapes, normalized, xs.first, xs.last,
        ys.first, ys.last] using eq
    rw [direct]
    ext shape
    simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    tauto

theorem raw_representative {n : ℕ} {s : Finset (ℕ × ℕ)} (raw : rawShapeSets n s) :
    ∃ rep ∈ representatives, ∃ (xs : Axis n rep.1) (ys : Axis n rep.2.1),
      s = (rep.2.2.map fun r => (stretchRectangle xs ys r).dimensions).toFinset := by
  rcases raw with first | second | third | fourth | fifth
  · obtain ⟨a, b, c, ha, hab, hbc, hcn, eq⟩ := first
    let xs : Axis n 1 := Axis.ofList [0, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    let ys : Axis n 4 := Axis.ofList [0, a, b, c, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    refine ⟨representatives[0], List.getElem_mem (by decide), xs, ys, ?_⟩
    simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
      fourShapes, normalized] using eq
  · obtain ⟨h, p, q, hh, hhn, hp, hpq, hqn, eq⟩ := second
    let xs : Axis n 2 := Axis.ofList [0, h, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    let ys : Axis n 3 := Axis.ofList [0, p, q, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    refine ⟨representatives[1], List.getElem_mem (by decide), xs, ys, ?_⟩
    simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
      fourShapes, normalized] using eq
  · obtain ⟨a, p, h, ha, han, hp, hph, hhn, eq⟩ := third
    let xs : Axis n 2 := Axis.ofList [0, a, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    let ys : Axis n 3 := Axis.ofList [0, p, h, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    refine ⟨representatives[2], List.getElem_mem (by decide), xs, ys, ?_⟩
    simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
      fourShapes, normalized] using eq
  · obtain ⟨a, p, q, ha, han, hp, hpq, hqn, eq⟩ := fourth
    by_cases same : p = q
    · subst q
      let xs : Axis n 2 := Axis.ofList [0, a, n] (by rfl)
        (by rfl) (by rfl) (by simp; omega)
      let ys : Axis n 2 := Axis.ofList [0, p, n] (by rfl)
        (by rfl) (by rfl) (by simp; omega)
      refine ⟨representatives[3], List.getElem_mem (by decide), xs, ys, ?_⟩
      simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
        fourShapes, normalized] using eq
    · have lt : p < q := lt_of_le_of_ne hpq same
      let xs : Axis n 2 := Axis.ofList [0, a, n] (by rfl)
        (by rfl) (by rfl) (by simp; omega)
      let ys : Axis n 3 := Axis.ofList [0, p, q, n] (by rfl)
        (by rfl) (by rfl) (by simp; omega)
      refine ⟨representatives[5], List.getElem_mem (by decide), xs, ys, ?_⟩
      simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
        fourShapes, normalized] using eq
  · obtain ⟨a, b, p, ha, hab, hbn, hp, hpn, eq⟩ := fifth
    let xs : Axis n 3 := Axis.ofList [0, a, b, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    let ys : Axis n 2 := Axis.ofList [0, p, n] (by rfl)
      (by rfl) (by rfl) (by simp; omega)
    refine ⟨representatives[4], List.getElem_mem (by decide), xs, ys, ?_⟩
    simpa [representatives, xs, ys, Axis.ofList, stretchRectangle, Rectangle.dimensions,
      fourShapes, normalized] using eq
theorem mem_tilingShapeSets_raw {n : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ tilingShapeSets n ↔ s.card = 4 ∧ rawShapeSets n s := by
  rw [mem_tilingShapeSets_representatives]
  constructor
  · rintro ⟨card, rep, mem, xs, ys, eq⟩
    exact ⟨card, representative_raw rep mem xs ys eq⟩
  · rintro ⟨card, raw⟩
    exact ⟨card, raw_representative raw⟩

theorem split_equal_height_is_parallel (n h p : ℕ) :
    fourShapes (normalized h p) (normalized h (h-p))
      (normalized n (n-h)) (normalized (n-h) h) =
    fourShapes (normalized h p) (normalized h (h-p))
      (normalized h (n-h)) (normalized (n-h) n) := by
  rw [normalized_comm n (n-h), normalized_comm (n-h) h]
  ext shape
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem fourShapes_card (a b c d : ℕ × ℕ) :
    (fourShapes a b c d).card = 4 ↔
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have eq := Multiset.toFinset_card_eq_card_iff_nodup
    (m := ([a,b,c,d] : Multiset (ℕ × ℕ)))
  change (fourShapes a b c d).card = 4 ↔ ([a,b,c,d] : List (ℕ × ℕ)).Nodup at eq
  rw [eq]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true]
  tauto

theorem split_distinct_iff (n a h p : ℕ)
    (apos : 0 < a) (an : a < n) (ppos : 0 < p) (ph : p < h) (hn : h < n)
    (different : a ≠ h) :
    (fourShapes (normalized a p) (normalized a (h-p)) (normalized n (n-h))
      (normalized (n-a) h)).card = 4 ↔ p ≠ h-p := by
  simp only [fourShapes_card, ne_eq, normalized_eq_iff]
  constructor
  · intro all eq
    exact all.1 (Or.inl ⟨by trivial, eq⟩)
  · intro unequal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega


end A387171

namespace A387171

def splitShapes (n h a p : ℕ) : Finset (ℕ × ℕ) :=
  fourShapes (normalized a p) (normalized a (h-p)) (normalized n (n-h))
    (normalized (n-a) h)

structure SplitParameters (n : ℕ) where
  height : ℕ
  width : ℕ
  split : ℕ
  height_lt : height < n
  width_pos : 0 < width
  width_lt : width < n
  width_ne : width ≠ height
  split_pos : 0 < split
  split_less : split < height-split

def SplitParameters.shapes {n : ℕ} (t : SplitParameters n) : Finset (ℕ × ℕ) :=
  splitShapes n t.height t.width t.split

theorem split_canonical {n h a p : ℕ} (hn : h < n) (apos : 0 < a) (an : a < n)
    (unequal : a ≠ h) (ppos : 0 < p) (ph : p < h)
    (distinct : (splitShapes n h a p).card = 4) :
    ∃ t : SplitParameters n, t.shapes = splitShapes n h a p := by
  have notHalf := (split_distinct_iff n a h p apos an ppos ph hn unequal).mp distinct
  rcases lt_or_gt_of_ne notHalf with small | big
  · exact ⟨⟨h, a, p, hn, apos, an, unequal, ppos, small⟩, rfl⟩
  · have complement : h-(h-p) = p := by omega
    let t : SplitParameters n := ⟨h, a, h-p, hn, apos, an, unequal, by omega, by omega⟩
    refine ⟨t, ?_⟩
    change splitShapes n h a (h-p) = splitShapes n h a p
    rw [splitShapes, splitShapes, complement]
    ext shape
    simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    tauto

theorem SplitParameters.card {n : ℕ} (t : SplitParameters n) : t.shapes.card = 4 := by
  have ph : t.split < t.height := by have := t.split_less; omega
  exact (split_distinct_iff n t.width t.height t.split t.width_pos t.width_lt t.split_pos
    ph t.height_lt t.width_ne).mpr (ne_of_lt t.split_less)

theorem SplitParameters.shapes_injective (n : ℕ) :
    Function.Injective (SplitParameters.shapes (n := n)) := by
  intro t u eq
  rcases t with ⟨h, a, p, hn, apos, an, ah, pp, ps⟩
  rcases u with ⟨k, b, q, kn, bpos, bn, bk, qp, qs⟩
  change splitShapes n h a p = splitShapes n k b q at eq
  have full : normalized n (n-h) ∈ splitShapes n k b q := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [splitShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at full
  have sameHeight : h = k := by rcases full with x | x | x | x <;> omega
  subst k
  have unsplit : normalized (n-a) h ∈ splitShapes n h b q := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [splitShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at unsplit
  have sameWidth : a = b := by rcases unsplit with x | x | x | x <;> omega
  subst b
  have small : normalized a p ∈ splitShapes n h a q := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [splitShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at small
  have sameSplit : p = q := by rcases small with x | x | x | x <;> omega
  subst q
  rfl

def parallelShapes (n h a b c : ℕ) : Finset (ℕ × ℕ) :=
  fourShapes (normalized h a) (normalized h b) (normalized h c) (normalized n (n-h))

theorem SplitParameters.ne_parallel {n : ℕ} (t : SplitParameters n)
    (k a b c : ℕ) (kn : k < n) (an : a < n) (bn : b < n) (cn : c < n) :
    t.shapes ≠ parallelShapes n k a b c := by
  intro eq
  rcases t with ⟨h, w, p, hn, wp, wn, wh, pp, ps⟩
  change splitShapes n h w p = parallelShapes n k a b c at eq
  have full : normalized n (n-h) ∈ parallelShapes n k a b c := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [parallelShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at full
  have sameHeight : k = h := by rcases full with x | x | x | x <;> omega
  subst k
  have split : normalized w p ∈ parallelShapes n h a b c := by
    rw [← eq]
    simp [splitShapes, fourShapes]
  simp only [parallelShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at split
  rcases split with x | x | x | x <;> omega

def splitWidths (n h : ℕ) : Finset ℕ := (Finset.Ioo 0 n).erase h

def splitHeights (h : ℕ) : Finset ℕ := Finset.Icc 1 ((h-1)/2)

theorem mem_splitWidths (n h a : ℕ) :
    a ∈ splitWidths n h ↔ a ≠ h ∧ 0 < a ∧ a < n := by
  simp [splitWidths]

theorem mem_splitHeights (h p : ℕ) :
    p ∈ splitHeights h ↔ 0 < p ∧ p < h-p := by
  simp only [splitHeights, Finset.mem_Icc]
  omega

theorem card_splitWidths (n h : ℕ) (hp : 0 < h) (hn : h < n) :
    (splitWidths n h).card = n-2 := by
  unfold splitWidths
  rw [Finset.card_erase_of_mem (Finset.mem_Ioo.mpr ⟨hp, hn⟩), Nat.card_Ioo]
  omega

theorem card_splitHeights (h : ℕ) :
    (splitHeights h).card = (h-1)/2 := by
  simp [splitHeights, Nat.card_Icc]

def splitParameterIndices (n : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Finset.Ioo 0 n).sigma fun h => splitWidths n h ×ˢ splitHeights h

def splitFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (splitParameterIndices n).image fun t => splitShapes n t.1 t.2.1 t.2.2

theorem split_index_valid (n : ℕ) (idx : Σ _ : ℕ, ℕ × ℕ)
    (mem : idx ∈ splitParameterIndices n) :
    ∃ p : SplitParameters n, p.height = idx.1 ∧ p.width = idx.2.1 ∧ p.split = idx.2.2 := by
  obtain ⟨hh, fiber⟩ := Finset.mem_sigma.mp mem
  obtain ⟨aw, pp⟩ := Finset.mem_product.mp fiber
  obtain ⟨different, apos, an⟩ := (mem_splitWidths _ _ _).mp aw
  obtain ⟨ppos, small⟩ := (mem_splitHeights _ _).mp pp
  exact ⟨⟨idx.1, idx.2.1, idx.2.2, (Finset.mem_Ioo.mp hh).2,
    apos, an, different, ppos, small⟩, rfl, rfl, rfl⟩

theorem mem_splitFamily {n : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ splitFamily n ↔ ∃ p : SplitParameters n, p.shapes = s := by
  rw [splitFamily, Finset.mem_image]
  constructor
  · rintro ⟨idx, mem, rfl⟩
    obtain ⟨p, hh, aw, pp⟩ := split_index_valid n idx mem
    exact ⟨p, by simp [SplitParameters.shapes, hh, aw, pp]⟩
  · rintro ⟨p, rfl⟩
    refine ⟨⟨p.height, p.width, p.split⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · have pos := p.split_pos
      have less := p.split_less
      have heightPos : 0 < p.height := by omega
      exact Finset.mem_Ioo.mpr ⟨heightPos, p.height_lt⟩
    · exact Finset.mem_product.mpr ⟨(mem_splitWidths _ _ _).mpr
        ⟨p.width_ne, p.width_pos, p.width_lt⟩,
        (mem_splitHeights _ _).mpr ⟨p.split_pos, p.split_less⟩⟩

theorem card_splitFamily (n : ℕ) :
    (splitFamily n).card = (n-2) * ∑ h ∈ Finset.Ioo 0 n, (h-1)/2 := by
  have noDuplicates :
      Set.InjOn (fun t => splitShapes n t.1 t.2.1 t.2.2) (splitParameterIndices n : Set (Σ _ : ℕ, ℕ × ℕ)) := by
    intro idx hi jdx hj eq
    obtain ⟨p, ph, pw, ps⟩ := split_index_valid n idx hi
    obtain ⟨q, qh, qw, qs⟩ := split_index_valid n jdx hj
    have same : p = q := SplitParameters.shapes_injective n (by simpa [SplitParameters.shapes,
      ph, pw, ps, qh, qw, qs] using eq)
    subst q
    rcases idx with ⟨i, a, b⟩
    rcases jdx with ⟨j, c, d⟩
    simp only at ph pw ps qh qw qs
    rw [← ph, ← pw, ← ps, ← qh, ← qw, ← qs]
  unfold splitFamily
  rw [Finset.card_image_iff.mpr noDuplicates, splitParameterIndices, Finset.card_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h mem
  obtain ⟨hp, hn⟩ := Finset.mem_Ioo.mp mem
  rw [Finset.card_product, card_splitWidths n h hp hn, card_splitHeights]

theorem splitFamily_subset (n : ℕ) : splitFamily n ⊆ tilingShapeSets n := by
  intro shapes mem
  obtain ⟨p, rfl⟩ := mem_splitFamily.mp mem
  rw [mem_tilingShapeSets_raw]
  have small := p.split_less
  refine ⟨p.card, Or.inr (Or.inr (Or.inl ?_))⟩
  exact ⟨p.width, p.split, p.height, p.width_pos, p.width_lt, p.split_pos,
    by omega, p.height_lt, rfl⟩

theorem splitFamily_of_raw {n h a p : ℕ} (hn : h < n) (apos : 0 < a) (an : a < n)
    (ppos : 0 < p) (ph : p < h) (distinct : (splitShapes n h a p).card = 4) :
    splitShapes n h a p ∈ splitFamily n ∨
      splitShapes n h a p = parallelShapes n h p (h-p) (n-h) := by
  by_cases eq : a = h
  · subst a
    exact Or.inr ((split_equal_height_is_parallel n h p).trans (by
      rw [parallelShapes, normalized_comm n (n-h)]))
  · exact Or.inl (mem_splitFamily.mpr (split_canonical hn apos an eq ppos ph distinct))

def splitHeightSum (n : ℕ) : ℕ := ∑ h ∈ Finset.Ioo 0 n, (h-1)/2

theorem splitHeightSum_succ (n : ℕ) (positive : 0 < n) :
    splitHeightSum (n+1) = splitHeightSum n + (n-1)/2 := by
  have insertLast : Finset.Ioo 0 (n+1) = insert n (Finset.Ioo 0 n) := by
    ext h
    simp only [Finset.mem_Ioo, Finset.mem_insert]
    omega
  unfold splitHeightSum
  rw [insertLast, Finset.sum_insert (by simp)]
  omega

theorem splitHeightSum_parity (t : ℕ) :
    splitHeightSum (2*t+1) = t*(t-1) ∧ splitHeightSum (2*t+2) = t^2 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have oddStep := splitHeightSum_succ (2*t+2) (by omega)
    have evenStep := splitHeightSum_succ (2*t+3) (by omega)
    have d1 : (2*t+2-1)/2 = t := by omega
    have d2 : (2*t+3-1)/2 = t+1 := by omega
    rw [ih.2, d1] at oddStep
    rw [oddStep, d2] at evenStep
    have a : 2*(t+1)+1 = 2*t+3 := by omega
    have b : 2*(t+1)+2 = 2*t+3+1 := by omega
    constructor
    · rw [a, ← show 2*t+2+1 = 2*t+3 by omega, oddStep, Nat.add_sub_cancel]
      ring
    · rw [b, evenStep]
      ring


end A387171

namespace A387171

def twoFullShapes (n b c p : ℕ) : Finset (ℕ × ℕ) :=
  fourShapes (normalized (n-b-c) p) (normalized (n-b-c) (n-p))
    (normalized b n) (normalized c n)

structure TwoFullParameters (n : ℕ) where
  smallWidth : ℕ
  largeWidth : ℕ
  height : ℕ
  width_pos : 0 < smallWidth
  ordered : smallWidth < largeWidth
  width_sum : smallWidth + largeWidth < n
  height_pos : 0 < height
  height_less : height < n-height

def TwoFullParameters.shapes {n : ℕ} (p : TwoFullParameters n) : Finset (ℕ × ℕ) :=
  twoFullShapes n p.smallWidth p.largeWidth p.height

theorem TwoFullParameters.card {n : ℕ} (p : TwoFullParameters n) : p.shapes.card = 4 := by
  rcases p with ⟨b, c, p, bp, bc, widths, pp, ps⟩
  change (twoFullShapes n b c p).card = 4
  simp only [twoFullShapes, fourShapes_card, ne_eq, normalized_eq_iff]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem TwoFullParameters.shapes_injective (n : ℕ) :
    Function.Injective (TwoFullParameters.shapes (n := n)) := by
  intro x y eq
  rcases x with ⟨b, c, p, bp, bc, widths, pp, ps⟩
  rcases y with ⟨d, e, q, dp, de, widths', qp, qs⟩
  change twoFullShapes n b c p = twoFullShapes n d e q at eq
  have matchesFull (u : ℕ) (hu : u < n) (mem : normalized u n ∈ twoFullShapes n b c p) :
      u = d ∨ u = e := by
    rw [eq] at mem
    simp only [twoFullShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false, normalized_eq_iff] at mem
    rcases mem with h | h | h | h <;> omega
  have bb := matchesFull b (by omega) (by simp [twoFullShapes, fourShapes])
  have cc := matchesFull c (by omega) (by simp [twoFullShapes, fourShapes])
  have bs : b = d := by omega
  have cs : c = e := by omega
  subst d
  subst e
  have height : normalized (n-b-c) p ∈ twoFullShapes n b c q := by
    rw [← eq]
    simp [twoFullShapes, fourShapes]
  simp only [twoFullShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at height
  have same : p = q := by rcases height with h | h | h | h <;> omega
  subst q
  rfl

set_option maxHeartbeats 1000000 in
theorem twoFull_canonical {n a b p : ℕ}
    (apos : 0 < a) (ab : a < b) (bn : b < n) (pp : 0 < p) (pn : p < n)
    (distinct : (fourShapes (normalized a p) (normalized a (n-p))
      (normalized (b-a) n) (normalized (n-b) n)).card = 4) :
    ∃ t : TwoFullParameters n, t.shapes =
      fourShapes (normalized a p) (normalized a (n-p))
        (normalized (b-a) n) (normalized (n-b) n) := by
  have all := (fourShapes_card _ _ _ _).mp distinct
  have ph : p ≠ n-p := fun eq => all.1 (congrArg (normalized a) eq)
  have widths : b-a ≠ n-b := fun eq => all.2.2.2.2.2 (congrArg (fun x => normalized x n) eq)
  let u := min (b-a) (n-b)
  let v := max (b-a) (n-b)
  let q := min p (n-p)
  have uv : u < v := min_lt_max.mpr widths
  have qsmall : q < n-q := by
    rcases le_total p (n-p) with le | le
    · simp [q, min_eq_left le]; omega
    · simp [q, min_eq_right le]; omega
  have total : u+v = n-a := by
    dsimp [u, v]
    rw [min_add_max]
    omega
  let t : TwoFullParameters n :=
    ⟨u, v, q, by simp [u]; omega, uv, by omega, by simp [q]; omega, qsmall⟩
  refine ⟨t, ?_⟩
  have widthBack : n-u-v = a := by omega
  change twoFullShapes n u v q = _
  rw [twoFullShapes, widthBack]
  rcases le_total (b-a) (n-b) with left | right <;>
    rcases le_total p (n-p) with small | large
  all_goals
    have pp' : n-(n-p) = p := by omega
    ext shape
    simp [u, v, q, fourShapes, *] <;> tauto

def fullWidthPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioo 0 n) ×ˢ (Finset.Ioo 0 n)).filter fun (b, c) => b < c ∧ b+c < n

theorem mem_fullWidthPairs (n b c : ℕ) :
    (b, c) ∈ fullWidthPairs n ↔ 0 < b ∧ b < c ∧ b+c < n := by
  simp only [fullWidthPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
  omega

def twoFullIndices (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (fullWidthPairs n) ×ˢ (splitHeights n)

def twoFullFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (twoFullIndices n).image fun ((b, c), p) => twoFullShapes n b c p

def twoFullParam {n b c p : ℕ} (mem : ((b, c), p) ∈ twoFullIndices n) :
    TwoFullParameters n := by
  have product := Finset.mem_product.mp mem
  have widths := (mem_fullWidthPairs n b c).mp product.1
  have heights := (mem_splitHeights n p).mp product.2
  exact ⟨b, c, p, widths.1, widths.2.1, widths.2.2, heights.1, heights.2⟩

theorem mem_twoFullFamily {n : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ twoFullFamily n ↔ ∃ p : TwoFullParameters n, p.shapes = s := by
  rw [twoFullFamily, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨b, c⟩, p⟩, mem, rfl⟩
    exact ⟨twoFullParam mem, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨((p.smallWidth, p.largeWidth), p.height), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (mem_fullWidthPairs _ _ _).mpr ⟨p.width_pos, p.ordered, p.width_sum⟩
    · exact (mem_splitHeights _ _).mpr ⟨p.height_pos, p.height_less⟩

theorem card_twoFullFamily (n : ℕ) :
    (twoFullFamily n).card = (fullWidthPairs n).card * ((n-1)/2) := by
  have inj : Set.InjOn (fun (t : (ℕ × ℕ) × ℕ) => twoFullShapes n t.1.1 t.1.2 t.2)
      (twoFullIndices n : Set ((ℕ × ℕ) × ℕ)) := by
    rintro ⟨⟨b,c⟩,p⟩ mem ⟨⟨d,e⟩,q⟩ mem' equal
    have same := TwoFullParameters.shapes_injective n
      (show (twoFullParam mem).shapes = (twoFullParam mem').shapes from equal)
    exact Prod.ext (Prod.ext (congrArg TwoFullParameters.smallWidth same)
      (congrArg TwoFullParameters.largeWidth same)) (congrArg TwoFullParameters.height same)
  unfold twoFullFamily
  rw [Finset.card_image_iff.mpr inj, twoFullIndices, Finset.card_product, card_splitHeights]

theorem twoFullFamily_subset (n : ℕ) : twoFullFamily n ⊆ tilingShapeSets n := by
  intro s mem
  obtain ⟨p, rfl⟩ := mem_twoFullFamily.mp mem
  rw [mem_tilingShapeSets_raw]
  let a := n-p.smallWidth-p.largeWidth
  let b := a+p.smallWidth
  have bounds := p.width_sum
  have pos := p.width_pos
  have order := p.ordered
  have split := p.height_less
  refine ⟨p.card, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  refine ⟨a, b, p.height, by dsimp [a]; omega, by dsimp [b]; omega,
    by dsimp [b, a]; omega, p.height_pos, by omega, ?_⟩
  change twoFullShapes n p.smallWidth p.largeWidth p.height =
    fourShapes (normalized a p.height) (normalized a (n-p.height))
      (normalized (b-a) n) (normalized (n-b) n)
  have hb : b-a = p.smallWidth := by dsimp [b]; omega
  have hn : n-b = p.largeWidth := by dsimp [b, a]; omega
  rw [hb, hn]
  rfl

theorem card_fullWidthPairs_step (n : ℕ) :
    (fullWidthPairs (n+2)).card = (fullWidthPairs n).card + (n-1) := by
  let first : ℕ → ℕ × ℕ := fun c => (1, c)
  let shift : ℕ × ℕ → ℕ × ℕ := fun (b,c) => (b+1, c+1)
  have firstInj : Function.Injective first := fun _ _ eq => congrArg Prod.snd eq
  have shiftInj : Function.Injective shift := by
    intro x y eq
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    have f := congrArg Prod.fst eq
    have s := congrArg Prod.snd eq
    change a+1 = c+1 at f
    change b+1 = d+1 at s
    exact Prod.ext (by omega) (by omega)
  have low : ((fullWidthPairs (n+2)).filter fun x => x.1 = 1) =
      (Finset.Icc 2 n).image first := by
    ext x
    obtain ⟨b, c⟩ := x
    simp only [Finset.mem_filter, mem_fullWidthPairs, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, bc, sum⟩, eq⟩
      change b = 1 at eq
      subst b
      exact ⟨c, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨d, hd, eq⟩
      change (1,d) = (b,c) at eq
      cases eq
      exact ⟨⟨by omega, by omega, by omega⟩, rfl⟩
  have high : ((fullWidthPairs (n+2)).filter fun x => x.1 ≠ 1) =
      (fullWidthPairs n).image shift := by
    ext x
    obtain ⟨b,c⟩ := x
    simp only [Finset.mem_filter, mem_fullWidthPairs, Finset.mem_image]
    constructor
    · rintro ⟨⟨bp, bc, sum⟩, ne⟩
      change b ≠ 1 at ne
      refine ⟨(b-1, c-1), (mem_fullWidthPairs _ _ _).mpr ⟨by omega, by omega, by omega⟩, ?_⟩
      exact Prod.ext (by change b-1+1=b; omega) (by change c-1+1=c; omega)
    · rintro ⟨⟨d,e⟩, hde, eq⟩
      obtain ⟨dp, order, sum⟩ := (mem_fullWidthPairs _ _ _).mp hde
      change (d+1,e+1) = (b,c) at eq
      cases eq
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  rw [← Finset.card_filter_add_card_filter_not (s := fullWidthPairs (n+2)) (fun x => x.1 = 1),
    low, high, Finset.card_image_of_injective _ firstInj, Finset.card_image_of_injective _ shiftInj,
    Nat.card_Icc]
  omega

theorem card_fullWidthPairs_parity (t : ℕ) :
    (fullWidthPairs (2*t+1)).card = t*(t-1) ∧ (fullWidthPairs (2*t+2)).card = t^2 := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    have oddStep := card_fullWidthPairs_step (2*t+1)
    have evenStep := card_fullWidthPairs_step (2*t+2)
    rw [ih.1] at oddStep
    rw [ih.2] at evenStep
    constructor
    · have source : 2*(t+1)+1 = 2*t+1+2 := by omega
      rw [source, oddStep, Nat.add_sub_cancel]
      cases t <;> simp [Nat.add_sub_cancel] <;> ring
    · have source : 2*(t+1)+2 = 2*t+2+2 := by omega
      rw [source, evenStep]
      have h : 2*t+2-1 = 2*t+1 := by omega
      rw [h]
      ring

def fullSideCount (n : ℕ) (s : Finset (ℕ × ℕ)) : ℕ :=
  (s.filter fun r => r.2 = n).card

theorem TwoFullParameters.fullSideCount {n : ℕ} (p : TwoFullParameters n) :
    A387171.fullSideCount n p.shapes = 2 := by
  rcases p with ⟨b, c, p, bp, bc, widths, pp, ps⟩
  change ((twoFullShapes n b c p).filter (fun r => r.2 = n)).card = 2
  have u : n-b-c < n := by omega
  have small : p < n := by omega
  have large : n-p < n := by omega
  have bN : b ≤ n := by omega
  have cN : c ≤ n := by omega
  have f : (twoFullShapes n b c p).filter (fun r => r.2 = n) =
      {normalized b n, normalized c n} := by
    ext r
    simp only [twoFullShapes, fourShapes, Finset.mem_filter, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    have low : (normalized (n-b-c) p).2 ≠ n := by
      unfold normalized
      exact (max_lt u small).ne
    have high : (normalized (n-b-c) (n-p)).2 ≠ n := by
      unfold normalized
      exact (max_lt u large).ne
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, eq⟩
      · exact (low eq).elim
      · exact (high eq).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), max_eq_right bN⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), max_eq_right cN⟩
  rw [f]
  have unequal : normalized b n ≠ normalized c n := by
    rw [ne_eq, normalized_eq_iff]
    omega
  simp [unequal]

theorem card_twoFullFamily_parity (t : ℕ) :
    (twoFullFamily (2*t+1)).card = t^2*(t-1) ∧
      (twoFullFamily (2*t+2)).card = t^3 := by
  have i : (2*t+1-1)/2 = t := by omega
  have j : (2*t+2-1)/2 = t := by omega
  constructor
  · rw [card_twoFullFamily, (card_fullWidthPairs_parity t).1, i]
    ring
  · rw [card_twoFullFamily, (card_fullWidthPairs_parity t).2, j]
    ring


end A387171

namespace A387171

def distinctParts (n k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powersetCard k).filter fun parts => ∑ p ∈ parts, p = n

theorem mem_distinctParts (n k : ℕ) (parts : Finset ℕ) :
    parts ∈ distinctParts n k ↔
      (∀ p ∈ parts, 1 ≤ p ∧ p ≤ n) ∧ parts.card = k ∧ ∑ p ∈ parts, p = n := by
  simp [distinctParts, Finset.subset_iff, and_assoc]

def stripFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (distinctParts n 4).image fun parts => parts.image (normalized n)

theorem normalized_fixed_injective (n : ℕ) : Function.Injective (normalized n) := by
  intro a b eq
  rw [normalized_eq_iff] at eq
  omega

theorem shapeImage_injective (n : ℕ) :
    Function.Injective (fun parts : Finset ℕ => parts.image (normalized n)) := by
  intro a b eq
  ext x
  have member (s : Finset ℕ) : normalized n x ∈ s.image (normalized n) ↔ x ∈ s := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨y, h, e⟩ => normalized_fixed_injective n e ▸ h, fun h => ⟨x, h, rfl⟩⟩
  change a.image (normalized n) = b.image (normalized n) at eq
  rw [← member a, ← member b, eq]

theorem card_stripFamily (n : ℕ) :
    (stripFamily n).card = (distinctParts n 4).card :=
  Finset.card_image_of_injective _ (shapeImage_injective n)

theorem four_strips_raw {n a b c : ℕ}
    (ap : 0 < a) (ab : a < b) (bc : b < c) (cn : c < n)
    (card : (fourShapes (normalized n a) (normalized n (b-a))
      (normalized n (c-b)) (normalized n (n-c))).card = 4) :
    fourShapes (normalized n a) (normalized n (b-a)) (normalized n (c-b))
      (normalized n (n-c)) ∈ stripFamily n := by
  let parts : Finset ℕ := {a, b-a, c-b, n-c}
  have imageEq : parts.image (normalized n) =
      fourShapes (normalized n a) (normalized n (b-a)) (normalized n (c-b))
        (normalized n (n-c)) := by simp [parts, fourShapes]
  have distinct := (fourShapes_card _ _ _ _).mp card
  have hne (x y : ℕ) (h : normalized n x ≠ normalized n y) : x ≠ y := fun e => h (e ▸ rfl)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := distinct
  have no1 := hne _ _ d1
  have no2 := hne _ _ d2
  have no3 := hne _ _ d3
  have no4 := hne _ _ d4
  have no5 := hne _ _ d5
  have no6 := hne _ _ d6
  apply Finset.mem_image.mpr
  refine ⟨parts, (mem_distinctParts n 4 parts).mpr ⟨?_, ?_, ?_⟩, imageEq⟩
  · intro p hp
    simp [parts] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  · rw [← Finset.card_image_of_injective parts (normalized_fixed_injective n), imageEq]
    exact card
  · simp [parts, Finset.sum_insert, no1, no2, no3, no4, no5, no6]
    omega

theorem stripFamily_subset (n : ℕ) : stripFamily n ⊆ tilingShapeSets n := by
  intro s mem
  obtain ⟨parts, inParts, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨positive, card, sum⟩ := (mem_distinctParts n 4 parts).mp inParts
  obtain ⟨a,b,c,d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.mp card
  have ap : 1 ≤ a := (positive a (by simp)).1
  have bp : 1 ≤ b := (positive b (by simp)).1
  have cp : 1 ≤ c := (positive c (by simp)).1
  have dp : 1 ≤ d := (positive d (by simp)).1
  have total : a+b+c+d = n := by
    simp [Finset.sum_insert, ab, ac, ad, bc, bd, cd] at sum
    omega
  apply mem_tilingShapeSets_raw.mpr
  refine ⟨by rw [Finset.card_image_of_injective _ (normalized_fixed_injective n)]; exact card,
    Or.inl ⟨a, a+b, a+b+c, by omega, by omega, by omega, by omega, ?_⟩⟩
  have last : n-(a+b+c) = d := by omega
  simp [last, fourShapes]

theorem distinctParts_lt {n k : ℕ} (many : 2 ≤ k) (parts : Finset ℕ)
    (mem : parts ∈ distinctParts n k) {p : ℕ} (hp : p ∈ parts) : p < n := by
  obtain ⟨positive, card, sum⟩ := (mem_distinctParts n k parts).mp mem
  have diff := Finset.card_erase_add_one hp
  have nonempty : 0 < (parts.erase p).card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp nonempty
  have qp := (positive q (Finset.mem_of_mem_erase hq)).1
  have below : q ≤ ∑ x ∈ parts.erase p, x :=
    Finset.single_le_sum (fun x _ => Nat.zero_le x) hq
  have eq := Finset.sum_erase_add (f := id) parts hp
  change (∑ x ∈ parts.erase p, x)+p = ∑ x ∈ parts, x at eq
  omega

def parallelFromParts (n h : ℕ) (parts : Finset ℕ) : Finset (ℕ × ℕ) :=
  insert (normalized n (n-h)) (parts.image (normalized h))

def parallelFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((Finset.Ioo 0 n) ×ˢ distinctParts n 3).image fun (h, parts) => parallelFromParts n h parts

theorem full_not_in_partsImage {n h : ℕ} (hn : h < n) {parts : Finset ℕ}
    (mem : parts ∈ distinctParts n 3) (x : ℕ) :
    normalized n x ∉ parts.image (normalized h) := by
  intro yes
  obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp yes
  have pn := distinctParts_lt (by decide) parts mem hp
  rw [normalized_eq_iff] at eq
  omega

theorem card_parallelFamily (n : ℕ) :
    (parallelFamily n).card = (n-1)*(distinctParts n 3).card := by
  have inj : Set.InjOn (fun x : ℕ × Finset ℕ => parallelFromParts n x.1 x.2)
      (((Finset.Ioo 0 n) ×ˢ distinctParts n 3 : Finset (ℕ × Finset ℕ)) : Set (ℕ × Finset ℕ)) := by
    rintro ⟨h, a⟩ ha ⟨j, b⟩ hb eq
    change parallelFromParts n h a = parallelFromParts n j b at eq
    obtain ⟨hm, am⟩ : h ∈ Finset.Ioo 0 n ∧ a ∈ distinctParts n 3 := Finset.mem_product.mp ha
    obtain ⟨jm, bm⟩ : j ∈ Finset.Ioo 0 n ∧ b ∈ distinctParts n 3 := Finset.mem_product.mp hb
    have hn := (Finset.mem_Ioo.mp hm).2
    have jn := (Finset.mem_Ioo.mp jm).2
    have full : normalized n (n-h) ∈ parallelFromParts n j b := by
      rw [← eq]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp full with same | impossible
    · have height : h = j := by have := normalized_fixed_injective n same; omega
      subst j
      have tails := congrArg (fun s : Finset (ℕ × ℕ) => s.erase (normalized n (n-h))) eq
      change (insert (normalized n (n-h)) (a.image (normalized h))).erase (normalized n (n-h)) =
        (insert (normalized n (n-h)) (b.image (normalized h))).erase (normalized n (n-h)) at tails
      rw [Finset.erase_insert (full_not_in_partsImage hn am _),
        Finset.erase_insert (full_not_in_partsImage hn bm _)] at tails
      exact Prod.ext rfl (shapeImage_injective h tails)
    · exact (full_not_in_partsImage jn bm _ impossible).elim
  unfold parallelFamily
  rw [Finset.card_image_iff.mpr inj, Finset.card_product, Nat.card_Ioo]
  simp

theorem parallel_three (n h a b c : ℕ) :
    parallelFromParts n h {a,b,c} = parallelShapes n h a b c := by
  ext shape
  simp [parallelFromParts, parallelShapes, fourShapes]
  tauto

theorem parallel_raw {n h p q : ℕ}
    (hp : 0 < h) (hn : h < n) (pp : 0 < p) (pq : p < q) (qn : q < n)
    (card : (parallelShapes n h p (q-p) (n-q)).card = 4) :
    parallelShapes n h p (q-p) (n-q) ∈ parallelFamily n := by
  let parts : Finset ℕ := {p, q-p, n-q}
  have distinct : p ≠ q-p ∧ p ≠ n-q ∧ q-p ≠ n-q := by
    obtain ⟨a,b,_,c,_,_⟩ := (fourShapes_card _ _ _ _).mp card
    exact ⟨fun eq => a (congrArg (normalized h) eq),
      fun eq => b (congrArg (normalized h) eq), fun eq => c (congrArg (normalized h) eq)⟩
  obtain ⟨ab, ac, bc⟩ := distinct
  apply Finset.mem_image.mpr
  refine ⟨(h, parts), Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨hp, hn⟩, ?_⟩,
    parallel_three n h p (q-p) (n-q)⟩
  apply (mem_distinctParts n 3 parts).mpr
  refine ⟨?_, Finset.card_eq_three.mpr ⟨_, _, _, ab, ac, bc, rfl⟩, ?_⟩
  · intro a ha
    simp [parts] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  · simp [parts, Finset.sum_insert, ab, ac, bc]
    omega

theorem parallelFamily_subset (n : ℕ) : parallelFamily n ⊆ tilingShapeSets n := by
  intro shapes mem
  obtain ⟨⟨h, parts⟩, domain, eq⟩ := Finset.mem_image.mp mem
  obtain ⟨hm, pm⟩ : h ∈ Finset.Ioo 0 n ∧ parts ∈ distinctParts n 3 := Finset.mem_product.mp domain
  obtain ⟨hp, hn⟩ := Finset.mem_Ioo.mp hm
  obtain ⟨positive, size, sum⟩ := (mem_distinctParts n 3 parts).mp pm
  have cardinal : (parallelFromParts n h parts).card = 4 := by
    unfold parallelFromParts
    rw [Finset.card_insert_of_notMem (full_not_in_partsImage hn pm _),
      Finset.card_image_of_injective _ (normalized_fixed_injective h), size]
  obtain ⟨a,b,c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.mp size
  have ap : 1 ≤ a := (positive a (by simp)).1
  have bp : 1 ≤ b := (positive b (by simp)).1
  have cp : 1 ≤ c := (positive c (by simp)).1
  have total : a+b+c = n := by
    simp [Finset.sum_insert, ab, ac, bc] at sum
    omega
  change parallelFromParts n h {a,b,c} = shapes at eq
  rw [← eq, mem_tilingShapeSets_raw]
  refine ⟨cardinal, Or.inr (Or.inl ⟨h, a, a+b, hp, hn, by omega, by omega, by omega, ?_⟩)⟩
  have last : n-(a+b) = c := by omega
  rw [parallel_three, normalized_comm (n-h) n, last, Nat.add_sub_cancel_left]
  rfl

theorem splitParallel_disjoint (n : ℕ) : Disjoint (splitFamily n) (parallelFamily n) := by
  rw [Finset.disjoint_left]
  intro s split parallel
  obtain ⟨t, ht⟩ := mem_splitFamily.mp split
  obtain ⟨⟨h, parts⟩, domain, eq⟩ := Finset.mem_image.mp parallel
  obtain ⟨hm, pm⟩ : h ∈ Finset.Ioo 0 n ∧ parts ∈ distinctParts n 3 := Finset.mem_product.mp domain
  have hn := (Finset.mem_Ioo.mp hm).2
  have card := ((mem_distinctParts _ _ _).mp pm).2.1
  obtain ⟨a,b,c, _, _, _, rfl⟩ := Finset.card_eq_three.mp card
  change parallelFromParts n h {a,b,c} = s at eq
  rw [parallel_three] at eq
  exact t.ne_parallel h a b c hn
    (distinctParts_lt (by decide) _ pm (by simp))
    (distinctParts_lt (by decide) _ pm (by simp))
    (distinctParts_lt (by decide) _ pm (by simp)) (ht.trans eq.symm)


end A387171

namespace A387171

private theorem sum_list_toFinset (parts : List ℕ) (distinct : parts.Nodup) :
    (∑ p ∈ parts.toFinset, p) = parts.sum := by
  induction parts with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨outside, nodup⟩ := List.nodup_cons.mp distinct
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using outside), List.sum_cons, ih nodup]

def gaps3 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter fun (u, v, w) => 6 + 3*u + 2*v + w = n

def partsFromGaps3 : ℕ × ℕ × ℕ → Finset ℕ
  | (u, v, w) => [u+1, u+v+2, u+v+w+3].toFinset

theorem sorted_partsFromGaps3 (u v w : ℕ) :
    (partsFromGaps3 (u, v, w)).sort = [u+1, u+v+2, u+v+w+3] := by
  let parts : List ℕ := [u+1, u+v+2, u+v+w+3]
  change parts.toFinset.sort = parts
  have sorted : parts.Pairwise (· < ·) := by
    simp [parts, List.pairwise_cons]; omega
  exact (List.toFinset_sort (r := (· ≤ ·)) (sorted.imp (fun {_ _} h => ne_of_lt h))).mpr
    (sorted.imp (fun {_ _} h => h.le))

theorem partsFromGaps3_injective : Function.Injective partsFromGaps3 := by
  rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ eq
  have lists := congrArg (fun s : Finset ℕ => s.sort) eq
  simp only [sorted_partsFromGaps3, List.cons.injEq, and_true] at lists
  simp only [Prod.mk.injEq]
  omega

theorem image_gaps3 (n : ℕ) :
    (gaps3 n).image partsFromGaps3 = distinctParts n 3 := by
  ext parts
  rw [Finset.mem_image, mem_distinctParts]
  constructor
  · rintro ⟨⟨u, v, w⟩, mem, rfl⟩
    have equation : 6 + 3*u + 2*v + w = n := (Finset.mem_filter.mp mem).2
    have inequalities : [u+1, u+v+2, u+v+w+3].Pairwise (· < ·) := by simp; omega
    have nd := inequalities.imp (fun {_ _} h => ne_of_lt h)
    change (∀ p ∈ [u+1, u+v+2, u+v+w+3].toFinset, 1 ≤ p ∧ p ≤ n) ∧
      ([u+1, u+v+2, u+v+w+3].toFinset : Finset ℕ).card = 3 ∧
      ∑ p ∈ ([u+1, u+v+2, u+v+w+3].toFinset : Finset ℕ), p = n
    refine ⟨?_, List.toFinset_card_of_nodup nd, ?_⟩
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl <;> omega
    rw [sum_list_toFinset _ nd]
    simp
    omega
  · rintro ⟨bounded, size, sum⟩
    have length : parts.sort.length = 3 := by simpa using size
    obtain ⟨a, b, c, listed⟩ := List.length_eq_three.mp length
    have sorted := parts.sortedLT_sort.pairwise
    rw [listed] at sorted
    have bounds : parts = {a, b, c} := by
      rw [← parts.sort_toFinset (· ≤ ·), listed]
      simp
    have pos : 1 ≤ a := bounded a (by rw [bounds]; simp) |>.1
    have ordered : a < b ∧ b < c := by
      simp at sorted
      omega
    have ne01 : a ≠ b := by omega
    have ne02 : a ≠ c := by omega
    have ne12 : b ≠ c := by omega
    have total : a+b+c = n := by
      rw [bounds] at sum
      simp [Finset.sum_insert, ne01, ne02, ne12] at sum
      omega
    refine ⟨(a-1, b-a-1, c-b-1), ?_, ?_⟩
    · simp only [gaps3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rw [bounds]
      unfold partsFromGaps3
      have g1 : a-1+1 = a := by omega
      have g2 : (a-1)+(b-a-1)+2 = b := by omega
      have g3 : (a-1)+(b-a-1)+(c-b-1)+3 = c := by omega
      simp [g1, g2, g3]

theorem card_distinctParts3 (n : ℕ) :
    (distinctParts n 3).card = (gaps3 n).card := by
  rw [← image_gaps3, Finset.card_image_of_injective _ partsFromGaps3_injective]


def gaps4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter fun (u, v, w, x) => 10 + 4*u + 3*v + 2*w + x = n

def partsFromGaps4 : ℕ × ℕ × ℕ × ℕ → Finset ℕ
  | (u, v, w, x) => [u+1, u+v+2, u+v+w+3, u+v+w+x+4].toFinset

theorem sorted_partsFromGaps4 (u v w x : ℕ) :
    (partsFromGaps4 (u, v, w, x)).sort = [u+1, u+v+2, u+v+w+3, u+v+w+x+4] := by
  let parts : List ℕ := [u+1, u+v+2, u+v+w+3, u+v+w+x+4]
  change parts.toFinset.sort = parts
  have sorted : parts.Pairwise (· < ·) := by
    simp [parts, List.pairwise_cons]; omega
  exact (List.toFinset_sort (r := (· ≤ ·)) (sorted.imp (fun {_ _} h => ne_of_lt h))).mpr
    (sorted.imp (fun {_ _} h => h.le))

theorem partsFromGaps4_injective : Function.Injective partsFromGaps4 := by
  rintro ⟨u, v, w, x⟩ ⟨u', v', w', x'⟩ eq
  have lists := congrArg (fun s : Finset ℕ => s.sort) eq
  simp only [sorted_partsFromGaps4, List.cons.injEq, and_true] at lists
  simp only [Prod.mk.injEq]
  omega

theorem image_gaps4 (n : ℕ) :
    (gaps4 n).image partsFromGaps4 = distinctParts n 4 := by
  ext parts
  rw [Finset.mem_image, mem_distinctParts]
  constructor
  · rintro ⟨⟨u, v, w, x⟩, mem, rfl⟩
    have equation : 10 + 4*u + 3*v + 2*w + x = n := (Finset.mem_filter.mp mem).2
    have inequalities : [u+1, u+v+2, u+v+w+3, u+v+w+x+4].Pairwise (· < ·) := by simp; omega
    have nd := inequalities.imp (fun {_ _} h => ne_of_lt h)
    change (∀ p ∈ [u+1, u+v+2, u+v+w+3, u+v+w+x+4].toFinset, 1 ≤ p ∧ p ≤ n) ∧
      ([u+1, u+v+2, u+v+w+3, u+v+w+x+4].toFinset : Finset ℕ).card = 4 ∧
      ∑ p ∈ ([u+1, u+v+2, u+v+w+3, u+v+w+x+4].toFinset : Finset ℕ), p = n
    refine ⟨?_, List.toFinset_card_of_nodup nd, ?_⟩
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl <;> omega
    rw [sum_list_toFinset _ nd]
    simp
    omega
  · rintro ⟨bounded, size, sum⟩
    have length : parts.sort.length = 4 := by simpa using size
    obtain ⟨a, b, c, d, listed⟩ := List.length_eq_four.mp length
    have sorted := parts.sortedLT_sort.pairwise
    rw [listed] at sorted
    have bounds : parts = {a, b, c, d} := by
      rw [← parts.sort_toFinset (· ≤ ·), listed]
      simp
    have pos : 1 ≤ a := bounded a (by rw [bounds]; simp) |>.1
    have ordered : a < b ∧ b < c ∧ c < d := by
      simp at sorted
      omega
    have ne01 : a ≠ b := by omega
    have ne02 : a ≠ c := by omega
    have ne03 : a ≠ d := by omega
    have ne12 : b ≠ c := by omega
    have ne13 : b ≠ d := by omega
    have ne23 : c ≠ d := by omega
    have total : a+b+c+d = n := by
      rw [bounds] at sum
      simp [Finset.sum_insert, ne01, ne02, ne03, ne12, ne13, ne23] at sum
      omega
    refine ⟨(a-1, b-a-1, c-b-1, d-c-1), ?_, ?_⟩
    · simp only [gaps4, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rw [bounds]
      unfold partsFromGaps4
      have g1 : a-1+1 = a := by omega
      have g2 : (a-1)+(b-a-1)+2 = b := by omega
      have g3 : (a-1)+(b-a-1)+(c-b-1)+3 = c := by omega
      have g4 : (a-1)+(b-a-1)+(c-b-1)+(d-c-1)+4 = d := by omega
      simp [g1, g2, g3, g4]

theorem card_distinctParts4 (n : ℕ) :
    (distinctParts n 4).card = (gaps4 n).card := by
  rw [← image_gaps4, Finset.card_image_of_injective _ partsFromGaps4_injective]



end A387171

namespace A387171

def columnShapes (n a p q : ℕ) : Finset (ℕ × ℕ) :=
  fourShapes (normalized a p) (normalized a (n-p))
    (normalized (n-a) q) (normalized (n-a) (n-q))

structure ColumnParameters (n : ℕ) where
  width : ℕ
  leftSplit : ℕ
  rightSplit : ℕ
  width_pos : 0 < width
  width_small : width ≤ n-width
  left_pos : 0 < leftSplit
  left_small : leftSplit < n-leftSplit
  right_pos : 0 < rightSplit
  right_small : rightSplit < n-rightSplit
  balanced_order : width = n-width → leftSplit < rightSplit
  common_order : leftSplit = rightSplit → width < leftSplit

def ColumnParameters.shapes {n : ℕ} (p : ColumnParameters n) : Finset (ℕ × ℕ) :=
  columnShapes n p.width p.leftSplit p.rightSplit

theorem ColumnParameters.card {n : ℕ} (t : ColumnParameters n) : t.shapes.card = 4 := by
  rcases t with ⟨a, p, q, ap, as, pp, ps, qp, qs, balanced, common⟩
  change (columnShapes n a p q).card = 4
  simp only [columnShapes, fourShapes_card, ne_eq, normalized_eq_iff]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem small_splits_recovered {n a p q b u v : ℕ}
    (as : a ≤ n-a) (bs : b ≤ n-b)
    (ps : p < n-p) (qs : q < n-q)
    (missing : a ≠ b) (eq : columnShapes n a p q = columnShapes n b u v) :
    p = b ∧ q = b := by
  have leftMem : normalized a p ∈ columnShapes n b u v := by
    rw [← eq]
    simp [columnShapes, fourShapes]
  have rightMem : normalized (n-a) q ∈ columnShapes n b u v := by
    rw [← eq]
    simp [columnShapes, fourShapes]
  simp only [columnShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at leftMem rightMem
  constructor
  · rcases leftMem with x | x | x | x <;> omega
  · rcases rightMem with x | x | x | x <;> omega

theorem ColumnParameters.shapes_injective (n : ℕ) :
    Function.Injective (ColumnParameters.shapes (n := n)) := by
  intro t s eq
  rcases t with ⟨a, p, q, ap, as, pp, ps, qp, qs, balanced, common⟩
  rcases s with ⟨b, u, v, bp, bs, up, us, vp, vs, balanced', common'⟩
  change columnShapes n a p q = columnShapes n b u v at eq
  have sameWidth : a = b := by
    by_contra diff
    obtain ⟨pb, qb⟩ := small_splits_recovered as bs ps qs diff eq
    obtain ⟨ua, va⟩ := small_splits_recovered bs as us vs (Ne.symm diff) eq.symm
    have ab := common (pb.trans qb.symm)
    have ba := common' (ua.trans va.symm)
    omega
  subst b
  have existsMatch (z : ℕ) (h : normalized a z ∈ columnShapes n a p q) :
      normalized a z ∈ columnShapes n a u v := eq ▸ h
  have first : normalized a p ∈ columnShapes n a u v := existsMatch p (by simp [columnShapes, fourShapes])
  have second : normalized (n-a) q ∈ columnShapes n a u v := by
    rw [← eq]
    simp [columnShapes, fourShapes]
  simp only [columnShapes, fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false, normalized_eq_iff] at first second
  by_cases balancedWidth : a = n-a
  · have pq := balanced balancedWidth
    have uv := balanced' balancedWidth
    have pMatch : p = u ∨ p = v := by rcases first with x | x | x | x <;> omega
    have qMatch : q = u ∨ q = v := by rcases second with x | x | x | x <;> omega
    have pu : p = u := by omega
    have qv : q = v := by omega
    subst u
    subst v
    rfl
  · have pu : p = u := by rcases first with x | x | x | x <;> omega
    subst u
    have qv : q = v := by rcases second with x | x | x | x <;> omega
    subst v
    rfl

theorem columnShapes_swap {n a : ℕ} (an : a ≤ n) (p q : ℕ) :
    columnShapes n (n-a) q p = columnShapes n a p q := by
  have back : n-(n-a) = a := by omega
  simp only [columnShapes, back]
  ext r
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem columnShapes_flip_left {n p : ℕ} (pn : p ≤ n) (a q : ℕ) :
    columnShapes n a (n-p) q = columnShapes n a p q := by
  have back : n-(n-p) = p := by omega
  simp only [columnShapes, back]
  ext r
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem columnShapes_flip_right {n q : ℕ} (qn : q ≤ n) (a p : ℕ) :
    columnShapes n a p (n-q) = columnShapes n a p q := by
  have back : n-(n-q) = q := by omega
  simp only [columnShapes, back]
  ext r
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem columnShapes_transpose (n a p : ℕ) :
    columnShapes n a p p = columnShapes n p a a := by
  simp only [columnShapes]
  rw [normalized_comm p a, normalized_comm p (n-a), normalized_comm (n-p) a,
    normalized_comm (n-p) (n-a)]
  ext r
  simp only [fourShapes, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private theorem columns_order_splits {n a p q : ℕ}
    (ap : 0 < a) (as : a ≤ n-a) (pp : 0 < p) (ps : p < n-p)
    (qp : 0 < q) (qs : q < n-q)
    (distinct : (columnShapes n a p q).card = 4) :
    ∃ t : ColumnParameters n, t.shapes = columnShapes n a p q := by
  have all := (fourShapes_card _ _ _ _).mp distinct
  by_cases equal : p = q
  · subst q
    have unbalanced : a ≠ n-a := by
      intro h
      exact all.2.1 (congrArg (fun x => normalized x p) h)
    have asymmetric : a ≠ p := by
      intro h
      subst a
      exact all.2.2.2.1 (normalized_comm p (n-p))
    rcases lt_or_gt_of_ne asymmetric with small | big
    · exact ⟨⟨a, p, p, ap, as, pp, ps, pp, ps, fun h => (unbalanced h).elim,
        fun _ => small⟩, rfl⟩
    · let t : ColumnParameters n := ⟨p, a, a, pp, ps.le, ap, by omega, ap, by omega,
        fun h => (ps.ne h).elim, fun _ => big⟩
      exact ⟨t, (columnShapes_transpose n a p).symm⟩
  · by_cases balance : a = n-a
    · rcases lt_or_gt_of_ne equal with ordered | reversed
      · exact ⟨⟨a, p, q, ap, as, pp, ps, qp, qs, fun _ => ordered,
          fun h => (equal h).elim⟩, rfl⟩
      · let t : ColumnParameters n := ⟨a, q, p, ap, as, qp, qs, pp, ps,
          fun _ => reversed, fun h => (equal h.symm).elim⟩
        refine ⟨t, ?_⟩
        change columnShapes n a q p = _
        conv_lhs => rw [balance]
        exact columnShapes_swap (by omega : a ≤ n) p q
    · exact ⟨⟨a, p, q, ap, as, pp, ps, qp, qs, fun h => (balance h).elim,
        fun h => (equal h).elim⟩, rfl⟩

theorem columns_canonical {n a p q : ℕ}
    (ap : 0 < a) (an : a < n) (pp : 0 < p) (pn : p < n)
    (qp : 0 < q) (qn : q < n) (distinct : (columnShapes n a p q).card = 4) :
    ∃ t : ColumnParameters n, t.shapes = columnShapes n a p q := by
  have all := (fourShapes_card _ _ _ _).mp distinct
  have pNe : p ≠ n-p := fun h => all.1 (congrArg (normalized a) h)
  have qNe : q ≠ n-q := fun h => all.2.2.2.2.2 (congrArg (normalized (n-a)) h)
  let ps := min p (n-p)
  let qs := min q (n-q)
  have hp : 0 < ps ∧ ps < n-ps := by
    rcases le_total p (n-p) with le | le
    · simp [ps, min_eq_left le]; omega
    · simp [ps, min_eq_right le]; omega
  have hq : 0 < qs ∧ qs < n-qs := by
    rcases le_total q (n-q) with le | le
    · simp [qs, min_eq_left le]; omega
    · simp [qs, min_eq_right le]; omega
  have eq : columnShapes n a ps qs = columnShapes n a p q := by
    calc
      _ = columnShapes n a p qs := by
        rcases le_total p (n-p) with le | le
        · simp [ps, min_eq_left le]
        · simpa [ps, min_eq_right le] using columnShapes_flip_left pn.le a qs
      _ = _ := by
        rcases le_total q (n-q) with le | le
        · simp [qs, min_eq_left le]
        · simpa [qs, min_eq_right le] using columnShapes_flip_right qn.le a p
  by_cases w : a ≤ n-a
  · obtain ⟨t, ht⟩ := columns_order_splits ap w hp.1 hp.2 hq.1 hq.2 (eq ▸ distinct)
    exact ⟨t, ht.trans eq⟩
  · have swapped := columnShapes_swap an.le ps qs
    have valid : (columnShapes n (n-a) qs ps).card = 4 := by rw [swapped, eq]; exact distinct
    obtain ⟨t, ht⟩ := columns_order_splits (by omega : 0 < n-a) (by omega)
      hq.1 hq.2 hp.1 hp.2 valid
    exact ⟨t, ht.trans (swapped.trans eq)⟩

def orderedSplits (n : ℕ) : Finset (ℕ × ℕ) :=
  (splitHeights n ×ˢ splitHeights n).filter fun x => x.1 < x.2

def columnsDifferent (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  splitHeights n ×ˢ (splitHeights n).offDiag

def columnsCommon (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedSplits n).image fun (a, p) => (a, p, p)

def columnsBalanced (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 0 < n ∧ n % 2 = 0 then (orderedSplits n).image fun pq => (n/2, pq) else ∅

def columnIndices (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  columnsDifferent n ∪ columnsCommon n ∪ columnsBalanced n

theorem mem_columnsDifferent (n a p q : ℕ) :
    (a,p,q) ∈ columnsDifferent n ↔
      a ∈ splitHeights n ∧ p ∈ splitHeights n ∧ q ∈ splitHeights n ∧ p ≠ q := by
  simp [columnsDifferent, Finset.mem_offDiag]

theorem mem_columnsCommon (n a p q : ℕ) :
    (a,p,q) ∈ columnsCommon n ↔ a ∈ splitHeights n ∧ p ∈ splitHeights n ∧ a < p ∧ p = q := by
  simp only [columnsCommon, orderedSplits, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨b, r, ⟨⟨bm, rm⟩, br⟩, rfl, rfl, rfl⟩
    exact ⟨bm, rm, br, rfl⟩
  · rintro ⟨am, pm, ap, rfl⟩
    exact ⟨a, p, ⟨⟨am, pm⟩, ap⟩, rfl, rfl, rfl⟩

theorem mem_columnsBalanced (n a p q : ℕ) :
    (a,p,q) ∈ columnsBalanced n ↔
      0 < a ∧ a = n-a ∧ p ∈ splitHeights n ∧ q ∈ splitHeights n ∧ p < q := by
  unfold columnsBalanced
  split
  · rename_i even
    simp only [orderedSplits, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨b,c,⟨⟨bm,cm⟩,bc⟩,rfl,rfl,rfl⟩
      exact ⟨by omega, by omega, bm, cm, bc⟩
    · rintro ⟨ap, balance, pm, qm, order⟩
      exact ⟨p,q,⟨⟨pm,qm⟩,order⟩,by omega,rfl,rfl⟩
  · rename_i odd
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨ap, equal, _, _, _⟩
    exact odd ⟨by omega, by omega⟩

theorem mem_columnIndices_iff (n a p q : ℕ) :
    (a,p,q) ∈ columnIndices n ↔
      (0 < a ∧ a ≤ n-a) ∧ (0 < p ∧ p < n-p) ∧ (0 < q ∧ q < n-q) ∧
      (a = n-a → p < q) ∧ (p = q → a < p) := by
  simp only [columnIndices, Finset.mem_union, mem_columnsDifferent, mem_columnsCommon,
    mem_columnsBalanced, mem_splitHeights]
  constructor
  · rintro ((⟨⟨ap,as⟩,⟨pp,ps⟩,⟨qp,qs⟩,neq⟩ | ⟨⟨ap,as⟩,⟨pp,ps⟩,ap',rfl⟩)
      | ⟨ap,bal,⟨pp,ps⟩,⟨qp,qs⟩,order⟩)
    · exact ⟨⟨ap, as.le⟩, ⟨pp, ps⟩, ⟨qp, qs⟩, by omega, by omega⟩
    · exact ⟨⟨ap, as.le⟩, ⟨pp, ps⟩, ⟨pp, ps⟩, by omega, fun _ => ap'⟩
    · exact ⟨⟨ap, bal.le⟩, ⟨pp, ps⟩, ⟨qp, qs⟩, fun _ => order, by omega⟩
  · rintro ⟨⟨ap,as⟩,⟨pp,ps⟩,⟨qp,qs⟩,balanced,common⟩
    rcases as.lt_or_eq with small | bal
    · by_cases eq : p = q
      · exact Or.inl (Or.inr ⟨⟨ap,small⟩,⟨pp,ps⟩,common eq,eq⟩)
      · exact Or.inl (Or.inl ⟨⟨ap,small⟩,⟨pp,ps⟩,⟨qp,qs⟩,eq⟩)
    · exact Or.inr ⟨ap,bal,⟨pp,ps⟩,⟨qp,qs⟩,balanced bal⟩

def columnParam {n a p q : ℕ} (mem : (a,p,q) ∈ columnIndices n) : ColumnParameters n :=
  let h := (mem_columnIndices_iff n a p q).mp mem
  ⟨a,p,q,h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2.1.1,h.2.2.1.2,h.2.2.2.1,h.2.2.2.2⟩

def columnFamily (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (columnIndices n).image fun (a,p,q) => columnShapes n a p q

theorem mem_columnFamily {n : ℕ} {s : Finset (ℕ × ℕ)} :
    s ∈ columnFamily n ↔ ∃ p : ColumnParameters n, p.shapes = s := by
  rw [columnFamily, Finset.mem_image]
  constructor
  · rintro ⟨⟨a,p,q⟩, mem, rfl⟩
    exact ⟨columnParam mem,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨(p.width,p.leftSplit,p.rightSplit), (mem_columnIndices_iff _ _ _ _).mpr
      ⟨⟨p.width_pos,p.width_small⟩,⟨p.left_pos,p.left_small⟩,⟨p.right_pos,p.right_small⟩,
        p.balanced_order,p.common_order⟩, rfl⟩

theorem card_columnFamily_eq (n : ℕ) :
    (columnFamily n).card = (columnIndices n).card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨a,p,q⟩ mem ⟨b,u,v⟩ mem' eq
  have same := ColumnParameters.shapes_injective n
    (show (columnParam mem).shapes = (columnParam mem').shapes from eq)
  exact Prod.ext (congrArg ColumnParameters.width same)
    (Prod.ext (congrArg ColumnParameters.leftSplit same) (congrArg ColumnParameters.rightSplit same))

theorem columnFamily_subset (n : ℕ) : columnFamily n ⊆ tilingShapeSets n := by
  intro s mem
  obtain ⟨t,rfl⟩ := mem_columnFamily.mp mem
  rcases t with ⟨a,p,q,ap,as,pp,ps,qp,qs,balanced,common⟩
  rw [mem_tilingShapeSets_raw]
  refine ⟨ColumnParameters.card _, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
  rcases le_total p q with le | le
  · exact ⟨a,p,q,ap,by omega,pp,le,by omega,rfl⟩
  · refine ⟨n-a,q,p,by omega,by omega,qp,le,by omega,?_⟩
    exact (columnShapes_swap (by omega : a ≤ n) p q).symm

theorem card_orderedSplits (n : ℕ) :
    (orderedSplits n).card = ((n-1)/2).choose 2 := by
  rw [orderedSplits, Finset.card_product_filter_lt, card_splitHeights]

theorem card_columnsCommon (n : ℕ) :
    (columnsCommon n).card = ((n-1)/2).choose 2 := by
  unfold columnsCommon
  rw [Finset.card_image_of_injective _ _, card_orderedSplits]
  rintro ⟨a,p⟩ ⟨b,q⟩ eq
  simp only [Prod.mk.injEq] at eq ⊢
  exact ⟨eq.1, eq.2.1⟩

theorem card_columnsBalanced (n : ℕ) :
    (columnsBalanced n).card = if 0 < n ∧ n%2 = 0 then ((n-1)/2).choose 2 else 0 := by
  unfold columnsBalanced
  split
  · rw [Finset.card_image_of_injective _ _, card_orderedSplits]
    intro p q eq
    exact congrArg Prod.snd eq
  · simp

theorem card_columnFamily (n : ℕ) :
    (columnFamily n).card =
      let t := (n-1)/2
      t*(t*t-t) + t.choose 2 + (if 0 < n ∧ n%2 = 0 then t.choose 2 else 0) := by
  have one : Disjoint (columnsDifferent n) (columnsCommon n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,p,q⟩ h h'
    exact ((mem_columnsDifferent _ _ _ _).mp h).2.2.2
      ((mem_columnsCommon _ _ _ _).mp h').2.2.2
  have two : Disjoint (columnsDifferent n ∪ columnsCommon n) (columnsBalanced n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,p,q⟩ h h'
    have balance := ((mem_columnsBalanced _ _ _ _).mp h').2.1
    rcases Finset.mem_union.mp h with h | h
    · have small := ((mem_splitHeights _ _).mp
        ((mem_columnsDifferent _ _ _ _).mp h).1).2
      omega
    · have small := ((mem_splitHeights _ _).mp
        ((mem_columnsCommon _ _ _ _).mp h).1).2
      omega
  rw [card_columnFamily_eq, columnIndices, Finset.card_union_of_disjoint two,
    Finset.card_union_of_disjoint one, card_columnsCommon, card_columnsBalanced,
    columnsDifferent, Finset.card_product, Finset.offDiag_card, card_splitHeights]


end A387171

namespace A387171

open A387171Model

private theorem normalized_full (n p : ℕ) (pn : p ≤ n) : (normalized n p).2 = n :=
  max_eq_left pn

private theorem normalized_nonfull {n p q : ℕ} (pn : p < n) (qn : q < n) :
    (normalized p q).2 ≠ n :=
  (max_lt pn qn).ne

theorem stripFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)} (mem : s ∈ stripFamily n) :
    fullSideCount n s = 4 := by
  obtain ⟨parts, hm, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨bound, size, _⟩ := (mem_distinctParts n 4 parts).mp hm
  have all : (parts.image (normalized n)).filter (fun r => r.2 = n) = parts.image (normalized n) := by
    ext r
    simp only [Finset.mem_filter, and_iff_left_iff_imp, Finset.mem_image]
    rintro ⟨p, hp, rfl⟩
    exact normalized_full n p (bound p hp).2
  rw [fullSideCount, all, Finset.card_image_of_injective _ (normalized_fixed_injective n), size]

theorem parallelFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)}
    (mem : s ∈ parallelFamily n) : fullSideCount n s = 1 := by
  obtain ⟨⟨h, parts⟩, product, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨hm, pm⟩ : h ∈ Finset.Ioo 0 n ∧ parts ∈ distinctParts n 3 := Finset.mem_product.mp product
  have hn := (Finset.mem_Ioo.mp hm).2
  change ((parallelFromParts n h parts).filter (fun r => r.2 = n)).card = 1
  have singleton : (parallelFromParts n h parts).filter (fun r => r.2 = n) =
      {normalized n (n-h)} := by
    ext r
    simp only [parallelFromParts, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨p, hp, rfl⟩, full⟩
      · rfl
      · exact (normalized_nonfull hn (distinctParts_lt (by decide) parts pm hp) full).elim
    · rintro rfl
      exact ⟨Or.inl rfl, normalized_full n (n-h) (Nat.sub_le ..)⟩
  rw [singleton, Finset.card_singleton]

theorem splitFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)}
    (mem : s ∈ splitFamily n) : fullSideCount n s = 1 := by
  obtain ⟨⟨h,a,p,hn,ap,an,ah,pp,ps⟩, rfl⟩ := mem_splitFamily.mp mem
  have pn : p < n := by omega
  have subn : h-p < n := by omega
  have other : n-a < n := by omega
  change ((splitShapes n h a p).filter (fun r => r.2 = n)).card = 1
  have singleton : (splitShapes n h a p).filter (fun r => r.2 = n) = {normalized n (n-h)} := by
    ext r
    simp only [splitShapes, fourShapes, Finset.mem_filter, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, full⟩
      · exact (normalized_nonfull an pn full).elim
      · exact (normalized_nonfull an subn full).elim
      · rfl
      · exact (normalized_nonfull other hn full).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), normalized_full n (n-h) (Nat.sub_le ..)⟩
  rw [singleton, Finset.card_singleton]

theorem columnFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)}
    (mem : s ∈ columnFamily n) : fullSideCount n s = 0 := by
  obtain ⟨⟨a,p,q,ap,as,pp,ps,qp,qs,_,_⟩, rfl⟩ := mem_columnFamily.mp mem
  have an : a < n := by omega
  have bn : n-a < n := by omega
  have pn : p < n := by omega
  have qn : q < n := by omega
  have pn' : n-p < n := by omega
  have qn' : n-q < n := by omega
  change ((columnShapes n a p q).filter (fun r => r.2 = n)).card = 0
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  simp only [columnShapes, fourShapes, Finset.mem_filter, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ⟨rfl | rfl | rfl | rfl, full⟩
  · exact normalized_nonfull an pn full
  · exact normalized_nonfull an pn' full
  · exact normalized_nonfull bn qn full
  · exact normalized_nonfull bn qn' full

theorem twoFullFamily_fullSideCount {n : ℕ} {s : Finset (ℕ × ℕ)}
    (mem : s ∈ twoFullFamily n) : fullSideCount n s = 2 := by
  obtain ⟨p, rfl⟩ := mem_twoFullFamily.mp mem
  exact p.fullSideCount

def allFamilies (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  stripFamily n ∪ parallelFamily n ∪ splitFamily n ∪ twoFullFamily n ∪ columnFamily n

theorem tilingShapeSets_eq (n : ℕ) : tilingShapeSets n = allFamilies n := by
  ext s
  constructor
  · intro mem
    obtain ⟨distinct, raw⟩ := mem_tilingShapeSets_raw.mp mem
    simp only [allFamilies, Finset.mem_union]
    rcases raw with strips | parallel | split | columns | two
    · obtain ⟨a,b,c,ap,ab,bc,cn,rfl⟩ := strips
      exact Or.inl (Or.inl (Or.inl (Or.inl (four_strips_raw ap ab bc cn distinct))))
    · obtain ⟨h,p,q,hp,hn,pp,pq,qn,rfl⟩ := parallel
      rw [normalized_comm (n-h) n] at distinct ⊢
      exact Or.inl (Or.inl (Or.inl (Or.inr (parallel_raw hp hn pp pq qn distinct))))
    · obtain ⟨a,p,h,ap,an,pp,ph,hn,rfl⟩ := split
      change (splitShapes n h a p).card = 4 at distinct
      rcases splitFamily_of_raw hn ap an pp ph distinct with member | eq
      · exact Or.inl (Or.inl (Or.inr member))
      · have card := distinct
        rw [eq] at card
        have parallelMem := parallel_raw (by omega : 0 < h) hn pp ph hn card
        have shapes : parallelShapes n h p (h-p) (n-h) ∈ parallelFamily n := parallelMem
        have member : splitShapes n h a p ∈ parallelFamily n := eq ▸ shapes
        exact Or.inl (Or.inl (Or.inl (Or.inr member)))
    · obtain ⟨a,p,q,ap,an,pp,pq,qn,rfl⟩ := columns
      exact Or.inr (mem_columnFamily.mpr (columns_canonical ap an pp (pq.trans_lt qn)
        (pp.trans_le pq) qn distinct))
    · obtain ⟨a,b,p,ap,ab,bn,pp,pn,rfl⟩ := two
      exact Or.inl (Or.inr (mem_twoFullFamily.mpr (twoFull_canonical ap ab bn pp pn distinct)))
  · simp only [allFamilies, Finset.mem_union]
    rintro ((((a | b) | c) | d) | e)
    · exact stripFamily_subset n a
    · exact parallelFamily_subset n b
    · exact splitFamily_subset n c
    · exact twoFullFamily_subset n d
    · exact columnFamily_subset n e

private theorem fullSideCount_disjoint {n i j : ℕ}
    (A B : Finset (Finset (ℕ × ℕ)))
    (a : ∀ s ∈ A, fullSideCount n s = i) (b : ∀ s ∈ B, fullSideCount n s = j)
    (different : i ≠ j) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro s ha hb
  exact different ((a s ha).symm.trans (b s hb))

theorem a_eq_family_counts (n : ℕ) :
    a n = (stripFamily n).card + (parallelFamily n).card + (splitFamily n).card +
      (twoFullFamily n).card + (columnFamily n).card := by
  have stripTag (s) (mem : s ∈ stripFamily n) := stripFamily_fullSideCount mem
  have parallelTag (s) (mem : s ∈ parallelFamily n) := parallelFamily_fullSideCount mem
  have splitTag (s) (mem : s ∈ splitFamily n) := splitFamily_fullSideCount mem
  have twoTag (s) (mem : s ∈ twoFullFamily n) := twoFullFamily_fullSideCount mem
  have columnTag (s) (mem : s ∈ columnFamily n) := columnFamily_fullSideCount mem
  have sp := fullSideCount_disjoint _ _ stripTag parallelTag (by decide)
  have ss : Disjoint (stripFamily n ∪ parallelFamily n) (splitFamily n) :=
    Finset.disjoint_union_left.mpr
      ⟨fullSideCount_disjoint _ _ stripTag splitTag (by decide),
        (splitParallel_disjoint n).symm⟩
  have st : Disjoint (stripFamily n ∪ parallelFamily n ∪ splitFamily n) (twoFullFamily n) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨fullSideCount_disjoint _ _ stripTag twoTag (by decide),
      fullSideCount_disjoint _ _ parallelTag twoTag (by decide)⟩,
      fullSideCount_disjoint _ _ splitTag twoTag (by decide)⟩
  have sc : Disjoint (stripFamily n ∪ parallelFamily n ∪ splitFamily n ∪ twoFullFamily n)
      (columnFamily n) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨⟨fullSideCount_disjoint _ _ stripTag columnTag (by decide),
      fullSideCount_disjoint _ _ parallelTag columnTag (by decide)⟩,
      fullSideCount_disjoint _ _ splitTag columnTag (by decide)⟩,
      fullSideCount_disjoint _ _ twoTag columnTag (by decide)⟩
  rw [a_eq_card, tilingShapeSets_eq, allFamilies, Finset.card_union_of_disjoint sc,
    Finset.card_union_of_disjoint st, Finset.card_union_of_disjoint ss,
    Finset.card_union_of_disjoint sp]

theorem a_eq_gap_counts (n : ℕ) :
    a n = (gaps4 n).card + (n-1)*(gaps3 n).card +
      (n-2)*(∑ h ∈ Finset.Ioo 0 n, (h-1)/2) +
      (fullWidthPairs n).card*((n-1)/2) + (columnFamily n).card := by
  rw [a_eq_family_counts, card_stripFamily, card_distinctParts4, card_parallelFamily,
    card_distinctParts3, card_splitFamily, card_twoFullFamily]

def splitContribution (n : ℕ) : ℕ :=
  (splitFamily n).card + (twoFullFamily n).card + (columnFamily n).card

theorem splitContribution_even (t : ℕ) :
    (splitContribution (2*t+2) : ℚ) = 4*(t : ℚ)^3-t := by
  by_cases h : t = 0
  · subst t
    decide +kernel
  have half : (2*t+2-1)/2 = t := by omega
  have even : 0 < 2*t+2 ∧ (2*t+2)%2 = 0 := ⟨by omega, by omega⟩
  have prev : (2*t+2)-2 = 2*t := by omega
  have square : t*t-t = t*(t-1) := by rw [Nat.mul_sub, Nat.mul_one]
  unfold splitContribution
  rw [card_splitFamily, (card_twoFullFamily_parity t).2, card_columnFamily, half]
  dsimp only
  rw [if_pos even, prev, square]
  change ((2*t*splitHeightSum (2*t+2) + t^3 +
    (t*(t*(t-1)) + t.choose 2 + t.choose 2) : ℕ) : ℚ) = _
  rw [(splitHeightSum_parity t).2]
  push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_choose_two]
  ring

theorem splitContribution_odd (t : ℕ) :
    (splitContribution (2*t+1) : ℚ) = 4*(t : ℚ)^3-9/2*(t : ℚ)^2+(t : ℚ)/2 := by
  by_cases h : t = 0
  · subst t
    decide +kernel
  have half : (2*t+1-1)/2 = t := by omega
  have odd : ¬ (0 < 2*t+1 ∧ (2*t+1)%2 = 0) := by omega
  have prev : (2*t+1)-2 = 2*t-1 := by omega
  have square : t*t-t = t*(t-1) := by rw [Nat.mul_sub, Nat.mul_one]
  unfold splitContribution
  rw [card_splitFamily, (card_twoFullFamily_parity t).1, card_columnFamily, half]
  dsimp only
  rw [if_neg odd, prev, square]
  change (((2*t-1)*splitHeightSum (2*t+1) + t^2*(t-1) +
    (t*(t*(t-1)) + t.choose 2 + 0) : ℕ) : ℚ) = _
  rw [(splitHeightSum_parity t).1]
  push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 1 ≤ 2*t),
    Nat.cast_choose_two]
  ring


end A387171

namespace A387171

open A387171Model PowerSeries Finset

/-- A geometric factor of step d contributes one term in each degree divisible by d. -/
noncomputable def geometricSeries (d : ℕ) : Series :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

theorem geometricSeries_cancel (d : ℕ) (positive : 0 < d) :
    (1 - (X : Series)^d) * geometricSeries d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [geometricSeries, coeff_mk]
  by_cases enough : d ≤ n
  · rw [if_pos enough, if_neg (by omega : n ≠ 0)]
    have modEq : d ∣ n - d ↔ d ∣ n := by
      constructor
      · intro h
        have total := Nat.dvd_add h (dvd_refl d)
        rwa [Nat.sub_add_cancel enough] at total
      · exact fun h => Nat.dvd_sub h (dvd_refl d)
    rw [if_congr modEq rfl rfl, sub_self]
  · rw [if_neg enough, sub_zero]
    by_cases zero : n = 0
    · simp [zero]
    · have notDvd : ¬ d ∣ n := fun h => enough (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) h)
      simp [notDvd, zero]

noncomputable def geometricProduct : List ℕ → Series
  | [] => 1
  | d :: ds => geometricSeries d * geometricProduct ds

noncomputable def geometricDenominator : List ℕ → Series
  | [] => 1
  | d :: ds => (1 - (X : Series)^d) * geometricDenominator ds

theorem geometricProduct_cancel (ds : List ℕ) (positive : ∀ d ∈ ds, 0 < d) :
    geometricDenominator ds * geometricProduct ds = 1 := by
  induction ds with
  | nil => simp [geometricDenominator, geometricProduct]
  | cons d ds ih =>
    have tail := ih (fun p h => positive p (List.mem_cons_of_mem _ h))
    simp only [geometricDenominator, geometricProduct]
    calc
      _ = ((1 - (X : Series)^d) * geometricSeries d) * (geometricDenominator ds * geometricProduct ds) := by ring
      _ = 1 := by rw [geometricSeries_cancel d (positive d List.mem_cons_self), tail, one_mul]

def weightCount : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | d :: ds, n => ∑ k ∈ range (n+1), if d ∣ k then weightCount ds (n-k) else 0

theorem coeff_geometricProduct (ds : List ℕ) (n : ℕ) :
    coeff n (geometricProduct ds) = (weightCount ds n : ℚ) := by
  induction ds generalizing n with
  | nil => rw [geometricProduct, coeff_one, weightCount]; split <;> simp
  | cons d ds ih =>
    rw [geometricProduct, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, weightCount, Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    rw [geometricSeries, coeff_mk, ih]
    split <;> simp_all

def weighted (ds xs : List ℕ) : ℕ := (List.zipWith (· * ·) ds xs).sum

def weightAssignments : List ℕ → ℕ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | d :: ds, n =>
    (range (n+1)).biUnion fun k =>
      if d ∣ k then (weightAssignments ds (n-k)).image (List.cons (k/d)) else ∅

theorem card_weightAssignments (ds : List ℕ) (n : ℕ) :
    (weightAssignments ds n).card = weightCount ds n := by
  induction ds generalizing n with
  | nil => simp [weightAssignments, weightCount]; split <;> simp
  | cons d ds ih =>
    rw [weightAssignments, weightCount, card_biUnion]
    · apply sum_congr rfl
      intro k _
      by_cases cert : d ∣ k
      · simp only [cert, if_true]
        rw [card_image_of_injective _ (by intro a b h; exact (List.cons.inj h).2), ih]
      · simp [cert]
    · intro j _ k _ ne
      refine disjoint_left.mpr (fun xs hj hk => ?_)
      by_cases hdj : d ∣ j
      · by_cases hdk : d ∣ k
        · simp only [if_pos hdj] at hj
          simp only [if_pos hdk] at hk
          obtain ⟨a, _, ea⟩ := mem_image.mp hj
          obtain ⟨b, _, eb⟩ := mem_image.mp hk
          have headEq : j/d = k/d := (List.cons.inj (ea.trans eb.symm)).1
          apply ne
          calc
            j = (j/d)*d := (Nat.div_mul_cancel hdj).symm
            _ = (k/d)*d := by rw [headEq]
            _ = k := Nat.div_mul_cancel hdk
        · simp [hdk] at hk
      · simp [hdj] at hj

theorem mem_weightAssignments (ds : List ℕ) (positive : ∀ d ∈ ds, 0 < d)
    (n : ℕ) (xs : List ℕ) :
    xs ∈ weightAssignments ds n ↔ xs.length = ds.length ∧ weighted ds xs = n := by
  induction ds generalizing n xs with
  | nil =>
    cases xs <;> by_cases h : n = 0 <;> simp [weightAssignments, weighted, h, eq_comm]
  | cons d ds ih =>
    have tail := fun p (h : p ∈ ds) => positive p (List.mem_cons_of_mem _ h)
    have hd : 0 < d := positive d List.mem_cons_self
    constructor
    · intro h
      obtain ⟨k, hk, member⟩ := mem_biUnion.mp h
      have bounded : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      by_cases cert : d ∣ k
      · rw [if_pos cert] at member
        obtain ⟨rest, mr, rfl⟩ := mem_image.mp member
        obtain ⟨len, mass⟩ := (ih tail _ _).mp mr
        refine ⟨by simp [len], ?_⟩
        change d*(k/d) + weighted ds rest = n
        rw [Nat.mul_comm d, Nat.div_mul_cancel cert, mass]
        omega
      · simp [cert] at member
    · intro h
      cases xs with
      | nil => simp at h
      | cons x xs =>
        have mass : d*x + weighted ds xs = n := by
          simpa [weighted] using h.2
        have le : d*x ≤ n := by omega
        refine mem_biUnion.mpr ⟨d*x, mem_range.mpr (Nat.lt_succ_of_le le), ?_⟩
        rw [if_pos (dvd_mul_right d x)]
        apply mem_image.mpr
        refine ⟨xs, (ih tail _ _).mpr ⟨by simpa using h.1, by omega⟩, ?_⟩
        simp [Nat.mul_div_cancel_left _ hd]

theorem coeff_shifted_geometricProduct (ds : List ℕ) (start n : ℕ) :
    coeff n ((X : Series)^start * geometricProduct ds) =
      if start ≤ n then ((weightAssignments ds (n-start)).card : ℚ) else 0 := by
  rw [coeff_X_pow_mul']
  split
  · rw [coeff_geometricProduct, card_weightAssignments]
  · rfl

theorem coeff_gaps3 (n : ℕ) :
    coeff n ((X : Series)^6 * geometricProduct [3, 2, 1]) = ((gaps3 n).card : ℚ) := by
  rw [coeff_shifted_geometricProduct]
  by_cases enough : 6 ≤ n
  · rw [if_pos enough]
    let encode : ℕ × ℕ × ℕ → List ℕ := fun (u,v,w) => [u,v,w]
    have injective : Function.Injective encode := by
      rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
      simpa [encode] using h
    have image : (gaps3 n).image encode = weightAssignments [3, 2, 1] (n-6) := by
      ext xs
      rw [mem_weightAssignments _ (by decide), Finset.mem_image]
      constructor
      · rintro ⟨⟨u,v,w⟩, mem, rfl⟩
        have accepted := (Finset.mem_filter.mp mem).2
        have mass : 6+3*u+2*v+1*w = n := by simpa using accepted
        refine ⟨rfl, ?_⟩
        simp [encode, weighted]
        omega
      · rintro ⟨length, mass⟩
        have length' : xs.length = 3 := length
        obtain ⟨u,v,w,rfl⟩ := List.length_eq_three.mp length'
        refine ⟨(u,v,w), ?_, rfl⟩
        simp only [gaps3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        simp [weighted] at mass
        omega
    rw [← image, Finset.card_image_of_injective _ injective]
  · rw [if_neg enough]
    have empty : gaps3 n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v,w⟩ mem
      have impossible := (Finset.mem_filter.mp mem).2
      simp at impossible
      omega
    simp [empty]

theorem coeff_gaps4 (n : ℕ) :
    coeff n ((X : Series)^10 * geometricProduct [4, 3, 2, 1]) = ((gaps4 n).card : ℚ) := by
  rw [coeff_shifted_geometricProduct]
  by_cases enough : 10 ≤ n
  · rw [if_pos enough]
    let encode : ℕ × ℕ × ℕ × ℕ → List ℕ := fun (u,v,w,x) => [u,v,w,x]
    have injective : Function.Injective encode := by
      rintro ⟨u,v,w,x⟩ ⟨u',v',w',x'⟩ h
      simpa [encode] using h
    have image : (gaps4 n).image encode = weightAssignments [4, 3, 2, 1] (n-10) := by
      ext xs
      rw [mem_weightAssignments _ (by decide), Finset.mem_image]
      constructor
      · rintro ⟨⟨u,v,w,x⟩, mem, rfl⟩
        have accepted := (Finset.mem_filter.mp mem).2
        have mass : 10+4*u+3*v+2*w+1*x = n := by simpa using accepted
        refine ⟨rfl, ?_⟩
        simp [encode, weighted]
        omega
      · rintro ⟨length, mass⟩
        have length' : xs.length = 4 := length
        obtain ⟨u,v,w,x,rfl⟩ := List.length_eq_four.mp length'
        refine ⟨(u,v,w,x), ?_, rfl⟩
        simp only [gaps4, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        simp [weighted] at mass
        omega
    rw [← image, Finset.card_image_of_injective _ injective]
  · rw [if_neg enough]
    have empty : gaps4 n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v,w,x⟩ mem
      have impossible := (Finset.mem_filter.mp mem).2
      simp at impossible
      omega
    simp [empty]


end A387171

namespace A387171

variable {K : Type*} [Field K] [CharZero K]

def distinctPartsThree (x : K) : K :=
  x^6 / ((1-x)*(1-x^2)*(1-x^3))

def distinctPartsFour (x : K) : K :=
  x^10 / ((1-x)*(1-x^2)*(1-x^3)*(1-x^4))

def weightedPartsThree (x : K) : K :=
  distinctPartsThree x * (5 + x/(1-x) + 2*x^2/(1-x^2) + 3*x^3/(1-x^3))

def firstPowers (y : K) : K := y/(1-y)^2
def secondPowers (y : K) : K := y*(1+y)/(1-y)^3
def thirdPowers (y : K) : K := y*(1+4*y+y^2)/(1-y)^4

def splitFamilies (x : K) : K :=
  let y := x^2
  x^2*(4*thirdPowers y-firstPowers y) +
    x*(4*thirdPowers y-9/2*secondPowers y+1/2*firstPowers y)

theorem family_series_identity (x : K)
    (h1 : 1-x ≠ 0) (h2 : 1-x^2 ≠ 0) (h3 : 1-x^3 ≠ 0) (h4 : 1-x^4 ≠ 0)
    (hp1 : 1+x ≠ 0) (hp2 : 1+x^2 ≠ 0) (hp3 : 1+x+x^2 ≠ 0) :
    distinctPartsFour x + weightedPartsThree x + splitFamilies x =
      x^4 * (3 + 18*x + 47*x^2 + 86*x^3 + 105*x^4 + 107*x^5 +
        77*x^6 + 45*x^7 + 17*x^8 + 5*x^9) /
        ((1-x)^4 * (1+x)^3 * (1+x^2) * (1+x+x^2)^2) := by
  unfold distinctPartsFour weightedPartsThree distinctPartsThree splitFamilies
    firstPowers secondPowers thirdPowers
  dsimp
  field_simp
  ring


end A387171

namespace A387171

open A387171Model PowerSeries

noncomputable def euler (s : Series) : Series := X * derivative ℚ s

theorem coeff_euler (s : Series) (n : ℕ) :
    coeff n (euler s) = (n : ℚ) * coeff n s := by
  cases n with
  | zero => simp [euler, coeff_zero_X_mul]
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

noncomputable def gapSeries3 : Series := X^6 * geometricProduct [3,2,1]
noncomputable def gapSeries4 : Series := X^10 * geometricProduct [4,3,2,1]
noncomputable def splitSeries : Series := PowerSeries.mk fun n => (splitContribution n : ℚ)

theorem generatingFunction_decomposition :
    generatingFunction = gapSeries4 + (euler gapSeries3-gapSeries3) + splitSeries := by
  ext n
  simp only [generatingFunction, coeff_mk, map_add, map_sub, coeff_euler,
    gapSeries3, gapSeries4, coeff_gaps3, coeff_gaps4, splitSeries, a_eq_gap_counts,
    splitContribution, card_splitFamily, card_twoFullFamily]
  have multiply : ((n-1 : ℕ) : ℚ)*((gaps3 n).card : ℚ) =
      (n : ℚ)*((gaps3 n).card : ℚ) - ((gaps3 n).card : ℚ) := by
    cases n with
    | zero => decide +kernel
    | succ n =>
      rw [Nat.cast_sub (by omega : 1 ≤ n+1)]
      simp
      ring
  push_cast
  rw [multiply]
  ring

theorem derivative_geometricSeries (d : ℕ) (positive : 0 < d) :
    derivative ℚ (geometricSeries d) =
      (d : Series) * X^(d-1) * geometricSeries d ^ 2 := by
  have relation := congrArg (derivative ℚ) (geometricSeries_cancel d positive)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_one, map_sub, derivative_one,
    derivative_pow, derivative_X, mul_one, zero_sub] at relation
  calc
    _ = geometricSeries d * ((1-X^d) * derivative ℚ (geometricSeries d)) := by
      rw [← mul_assoc, mul_comm (geometricSeries d) (1-X^d),
        geometricSeries_cancel d positive, one_mul]
    _ = (d : Series) * X^(d-1) * geometricSeries d ^ 2 := by
      linear_combination geometricSeries d * relation

noncomputable def halfEuler (s : Series) : Series := C (1/2 : ℚ) * euler s

theorem coeff_halfEuler (s : Series) (n : ℕ) :
    coeff n (halfEuler s) = ((n : ℚ)/2) * coeff n s := by
  rw [halfEuler, coeff_C_mul, coeff_euler]
  ring

noncomputable def evenGeometric : Series := geometricSeries 2
noncomputable def firstEvenPowers : Series := halfEuler evenGeometric
noncomputable def secondEvenPowers : Series := halfEuler firstEvenPowers
noncomputable def thirdEvenPowers : Series := halfEuler secondEvenPowers

theorem coeff_evenPowers (n : ℕ) :
    coeff n firstEvenPowers = (if 2 ∣ n then (n : ℚ)/2 else 0) ∧
    coeff n secondEvenPowers = (if 2 ∣ n then ((n : ℚ)/2)^2 else 0) ∧
    coeff n thirdEvenPowers = (if 2 ∣ n then ((n : ℚ)/2)^3 else 0) := by
  simp only [firstEvenPowers, secondEvenPowers, thirdEvenPowers, coeff_halfEuler,
    evenGeometric, geometricSeries, coeff_mk]
  split <;> (refine ⟨?_, ?_, ?_⟩) <;> ring

private theorem half_add_half : C (1/2 : ℚ) + C (1/2 : ℚ) = (1 : Series) := by
  rw [← map_add]
  norm_num

theorem firstEvenPowers_eq :
    firstEvenPowers = X^2 * evenGeometric^2 := by
  rw [firstEvenPowers, halfEuler, euler, evenGeometric, derivative_geometricSeries 2 (by decide)]
  norm_num [Nat.reduceSub]
  linear_combination (X^2 * geometricSeries 2 ^ 2) * half_add_half

theorem secondEvenPowers_eq :
    secondEvenPowers = X^2 * evenGeometric^2 + 2*X^4*evenGeometric^3 := by
  rw [secondEvenPowers, firstEvenPowers_eq, halfEuler, euler]
  simp only [Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_X, Nat.reduceSub, mul_one]
  rw [evenGeometric, derivative_geometricSeries 2 (by decide)]
  linear_combination (X^2 * geometricSeries 2 ^ 2 + 2*X^4*geometricSeries 2 ^ 3) * half_add_half

theorem thirdEvenPowers_eq :
    thirdEvenPowers = X^2 * evenGeometric^2 + 6*X^4*evenGeometric^3 + 6*X^6*evenGeometric^4 := by
  have zero : derivative ℚ (2 : Series) = 0 := (derivative ℚ).map_natCast 2
  rw [thirdEvenPowers, secondEvenPowers_eq, halfEuler, euler]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_pow, derivative_X,
    Nat.reduceSub, mul_one, zero, mul_zero, add_zero]
  rw [evenGeometric, derivative_geometricSeries 2 (by decide)]
  linear_combination (X^2 * geometricSeries 2 ^ 2 + 6*X^4*geometricSeries 2 ^ 3 +
    6*X^6*geometricSeries 2 ^ 4) * half_add_half

theorem splitSeries_eq :
    splitSeries = X^2*(4*thirdEvenPowers-firstEvenPowers) +
      X*(4*thirdEvenPowers-C (9/2)*secondEvenPowers+C (1/2)*firstEvenPowers) := by
  ext n
  have four (s : Series) (k : ℕ) : coeff k (4*s) = 4*coeff k s := by
    have eq : (4 : Series) = C (4 : ℚ) := (map_natCast (C : ℚ →+* Series) 4).symm
    rw [eq, coeff_C_mul]
  simp only [splitSeries, coeff_mk, map_add, coeff_X_pow_mul']
  by_cases atZero : n = 0
  · subst n
    rw [show splitContribution 0 = 0 by decide +kernel, coeff_zero_X_mul]
    simp
  have one : 1 ≤ n := by omega
  rw [show (X : Series) = X^1 by simp, coeff_X_pow_mul', if_pos one]
  simp only [map_add, map_sub, coeff_C_mul, four]
  by_cases even : 2 ∣ n
  · obtain ⟨k, nform⟩ := even
    have kpos : 0 < k := by omega
    let t := k-1
    have ne : n = 2*t+2 := by dsimp [t]; omega
    rw [ne, splitContribution_even, if_pos (by omega : 2 ≤ 2*t+2),
      show 2*t+2-2 = 2*t by omega, show 2*t+2-1 = 2*t+1 by omega]
    simp only [(coeff_evenPowers (2*t)).1, (coeff_evenPowers (2*t)).2.2,
      (coeff_evenPowers (2*t+1)).1, (coeff_evenPowers (2*t+1)).2.1,
      (coeff_evenPowers (2*t+1)).2.2,
      if_pos (show 2 ∣ 2*t from dvd_mul_right _ _),
      if_neg (show ¬ 2 ∣ 2*t+1 by omega)]
    push_cast
    ring
  · let t := n/2
    have no : n = 2*t+1 := by dsimp [t]; omega
    rw [no, splitContribution_odd, show 2*t+1-1 = 2*t by omega]
    have vanish :
        (if 2 ≤ 2*t+1 then 4*coeff (2*t+1-2) thirdEvenPowers -
          coeff (2*t+1-2) firstEvenPowers else 0) = 0 := by
      split
      · rename_i enough
        have odd : ¬ 2 ∣ 2*t+1-2 := by omega
        rw [(coeff_evenPowers _).1, (coeff_evenPowers _).2.2]
        simp only [if_neg odd, mul_zero, sub_self]
      · rfl
    rw [vanish]
    simp only [(coeff_evenPowers (2*t)).1, (coeff_evenPowers (2*t)).2.1,
      (coeff_evenPowers (2*t)).2.2, if_pos (show 2 ∣ 2*t from dvd_mul_right _ _)]
    push_cast
    ring


end A387171

namespace A387171

open A387171Model PowerSeries

theorem weighted_gapSeries3 :
    euler gapSeries3-gapSeries3 = gapSeries3 *
      (5+X*geometricSeries 1+2*X^2*geometricSeries 2+3*X^3*geometricSeries 3) := by
  simp only [euler, gapSeries3, geometricProduct, mul_one, Derivation.leibniz, smul_eq_mul,
    derivative_pow, derivative_X, Nat.reduceSub]
  rw [derivative_geometricSeries 1 (by decide), derivative_geometricSeries 2 (by decide),
    derivative_geometricSeries 3 (by decide)]
  norm_num
  ring

abbrev SeriesField := FractionRing Series

noncomputable def seriesEmbedding : Series →+* SeriesField := algebraMap Series SeriesField

private theorem embedding_injective : Function.Injective seriesEmbedding :=
  IsFractionRing.injective Series SeriesField

local instance : CharZero SeriesField where
  cast_injective := by
    intro a b eq
    have plain : (a : Series) = (b : Series) :=
      embedding_injective (by simpa only [map_natCast] using eq)
    apply CharZero.cast_injective (R := ℚ)
    simpa only [map_natCast] using congrArg constantCoeff plain

@[simp] private theorem embedding_2 :
    seriesEmbedding (2 : Series) = 2 := map_natCast seriesEmbedding 2

@[simp] private theorem embedding_3 :
    seriesEmbedding (3 : Series) = 3 := map_natCast seriesEmbedding 3

@[simp] private theorem embedding_4 :
    seriesEmbedding (4 : Series) = 4 := map_natCast seriesEmbedding 4

@[simp] private theorem embedding_5 :
    seriesEmbedding (5 : Series) = 5 := map_natCast seriesEmbedding 5

@[simp] private theorem embedding_6 :
    seriesEmbedding (6 : Series) = 6 := map_natCast seriesEmbedding 6

@[simp] private theorem embedding_17 :
    seriesEmbedding (17 : Series) = 17 := map_natCast seriesEmbedding 17

@[simp] private theorem embedding_18 :
    seriesEmbedding (18 : Series) = 18 := map_natCast seriesEmbedding 18

@[simp] private theorem embedding_45 :
    seriesEmbedding (45 : Series) = 45 := map_natCast seriesEmbedding 45

@[simp] private theorem embedding_47 :
    seriesEmbedding (47 : Series) = 47 := map_natCast seriesEmbedding 47

@[simp] private theorem embedding_77 :
    seriesEmbedding (77 : Series) = 77 := map_natCast seriesEmbedding 77

@[simp] private theorem embedding_86 :
    seriesEmbedding (86 : Series) = 86 := map_natCast seriesEmbedding 86

@[simp] private theorem embedding_105 :
    seriesEmbedding (105 : Series) = 105 := map_natCast seriesEmbedding 105

@[simp] private theorem embedding_107 :
    seriesEmbedding (107 : Series) = 107 := map_natCast seriesEmbedding 107

private theorem embedding_C (q : ℚ) : seriesEmbedding (C q) = (q : SeriesField) :=
  map_ratCast (seriesEmbedding.comp (C : ℚ →+* Series)) q

private theorem one_sub_power_nonzero (d : ℕ) (positive : 0 < d) :
    1 - (seriesEmbedding X)^d ≠ 0 := by
  intro zero
  have same : seriesEmbedding (1-(X : Series)^d) = seriesEmbedding 0 := by simpa using zero
  have plain := embedding_injective same
  have coeff := congrArg constantCoeff plain
  simp [map_sub, map_pow, Nat.ne_of_gt positive] at coeff

private theorem embedding_geometric (d : ℕ) (positive : 0 < d) :
    seriesEmbedding (geometricSeries d) = (1-(seriesEmbedding X)^d)⁻¹ := by
  have identity := congrArg seriesEmbedding (geometricSeries_cancel d positive)
  simp only [map_mul, map_sub, map_one, map_pow] at identity
  exact eq_inv_of_mul_eq_one_right identity

private theorem embedding_gap3 :
    seriesEmbedding gapSeries3 = distinctPartsThree (seriesEmbedding X) := by
  simp [gapSeries3, geometricProduct, embedding_geometric, distinctPartsThree, div_eq_mul_inv]

private theorem embedding_gap4 :
    seriesEmbedding gapSeries4 = distinctPartsFour (seriesEmbedding X) := by
  simp [gapSeries4, geometricProduct, embedding_geometric, distinctPartsFour, div_eq_mul_inv]

private theorem embedding_weighted_gap3 :
    seriesEmbedding (euler gapSeries3-gapSeries3) = weightedPartsThree (seriesEmbedding X) := by
  rw [weighted_gapSeries3]
  simp [embedding_gap3, weightedPartsThree, embedding_geometric, div_eq_mul_inv]

private theorem embedding_first :
    seriesEmbedding firstEvenPowers = firstPowers ((seriesEmbedding X)^2) := by
  simp [firstEvenPowers_eq, evenGeometric, embedding_geometric, firstPowers, div_eq_mul_inv]

private theorem embedding_second :
    seriesEmbedding secondEvenPowers = secondPowers ((seriesEmbedding X)^2) := by
  rw [secondEvenPowers_eq]
  simp [evenGeometric, embedding_geometric, secondPowers]
  have h := one_sub_power_nonzero 2 (by decide)
  field_simp
  ring

private theorem embedding_third :
    seriesEmbedding thirdEvenPowers = thirdPowers ((seriesEmbedding X)^2) := by
  rw [thirdEvenPowers_eq]
  simp [evenGeometric, embedding_geometric, thirdPowers]
  have h := one_sub_power_nonzero 2 (by decide)
  field_simp
  ring

private theorem embedding_split :
    seriesEmbedding splitSeries = splitFamilies (seriesEmbedding X) := by
  rw [splitSeries_eq]
  have half : seriesEmbedding (C ((2 : ℚ)⁻¹)) = (2 : SeriesField)⁻¹ := by
    rw [embedding_C]
    norm_num
  have nine : seriesEmbedding (C (9/2 : ℚ)) = (9/2 : SeriesField) := by
    rw [embedding_C]
    norm_num
  simp [splitFamilies, embedding_first, embedding_second, embedding_third, half, nine]

private theorem embedding_plus_nonzero :
    1 + seriesEmbedding X ≠ 0 ∧ 1 + (seriesEmbedding X)^2 ≠ 0 ∧
      1 + seriesEmbedding X + (seriesEmbedding X)^2 ≠ 0 := by
  constructor
  · intro h
    have z : seriesEmbedding (1+X) = seriesEmbedding 0 := by simpa using h
    have eq := congrArg constantCoeff (embedding_injective z)
    simp at eq
  constructor
  · intro h
    have z : seriesEmbedding (1+X^2) = seriesEmbedding 0 := by simpa using h
    have eq := congrArg constantCoeff (embedding_injective z)
    simp at eq
  · intro h
    have z : seriesEmbedding (1+X+X^2) = seriesEmbedding 0 := by simpa using h
    have eq := congrArg constantCoeff (embedding_injective z)
    simp at eq

theorem generating_function : denominator * generatingFunction = numerator := by
  apply embedding_injective
  rw [map_mul, generatingFunction_decomposition, map_add, map_add, embedding_gap4,
    embedding_weighted_gap3, embedding_split]
  obtain ⟨p1,p2,p3⟩ := embedding_plus_nonzero
  have h1 := one_sub_power_nonzero 1 (by decide)
  simp only [pow_one] at h1
  rw [family_series_identity _ h1 (one_sub_power_nonzero 2 (by decide))
    (one_sub_power_nonzero 3 (by decide)) (one_sub_power_nonzero 4 (by decide)) p1 p2 p3]
  simp [denominator, numerator]
  field_simp


end A387171

namespace A387171

open A387171Model PowerSeries

private theorem expanded_denominator :
    denominator = 1+X-X^2-3*X^3-3*X^4+X^5+4*X^6+4*X^7+X^8-
      3*X^9-3*X^10-X^11+X^12+X^13 := by
  unfold denominator
  ring

theorem ordinary_recurrence (n : ℕ) (hn : 14 ≤ n) :
    (a n : ℤ) =
      -(a (n-1) : ℤ) + a (n-2) + 3*(a (n-3) : ℤ) + 3*(a (n-4) : ℤ) -
      a (n-5) - 4*(a (n-6) : ℤ) - 4*(a (n-7) : ℤ) - a (n-8) +
      3*(a (n-9) : ℤ) + 3*(a (n-10) : ℤ) + a (n-11) - a (n-12) - a (n-13) := by
  have const (k : ℕ) (p : Series) (r : ℕ) :
      coeff k ((r : Series)*p) = (r : ℚ)*coeff k p := by
    rw [← map_natCast (C : ℚ →+* Series) r, coeff_C_mul]
  have three (k : ℕ) (p : Series) : coeff k (3*p) = 3*coeff k p := const k p 3
  have four (k : ℕ) (p : Series) : coeff k (4*p) = 4*coeff k p := const k p 4
  have zero : coeff n numerator = 0 := by
    unfold numerator
    rw [coeff_X_pow_mul', if_pos (by omega : 4 ≤ n)]
    have out (r k : ℕ) (bound : k < n-4) : coeff (n-4) ((r : Series)*X^k) = 0 := by
      rw [const, coeff_X_pow, if_neg (ne_of_gt bound), mul_zero]
    have c0 : coeff (n-4) (3 : Series) = 0 := by simpa using out 3 0 (by omega)
    have c1 : coeff (n-4) (18*X : Series) = 0 := by simpa using out 18 1 (by omega)
    have c2 : coeff (n-4) (47*X^2 : Series) = 0 := out 47 2 (by omega)
    have c3 : coeff (n-4) (86*X^3 : Series) = 0 := out 86 3 (by omega)
    have c4 : coeff (n-4) (105*X^4 : Series) = 0 := out 105 4 (by omega)
    have c5 : coeff (n-4) (107*X^5 : Series) = 0 := out 107 5 (by omega)
    have c6 : coeff (n-4) (77*X^6 : Series) = 0 := out 77 6 (by omega)
    have c7 : coeff (n-4) (45*X^7 : Series) = 0 := out 45 7 (by omega)
    have c8 : coeff (n-4) (17*X^8 : Series) = 0 := out 17 8 (by omega)
    have c9 : coeff (n-4) (5*X^9 : Series) = 0 := out 5 9 (by omega)
    simp only [map_add, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, add_zero]
  have shiftOne : coeff n (X * generatingFunction) = (a (n-1) : ℚ) := by
    rw [← pow_one (X : Series), coeff_X_pow_mul', if_pos (by omega : 1 ≤ n)]
    simp only [generatingFunction, coeff_mk]
  have h := congrArg (coeff n) generating_function
  rw [expanded_denominator, zero] at h
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, three, four,
    shiftOne, coeff_X_pow_mul'] at h
  simp only [generatingFunction, coeff_mk] at h
  simp only [if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
    if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega),
    if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega),
    if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_pos (show 13 ≤ n by omega)] at h
  have rational :
      (a n : ℚ) = -(a (n-1) : ℚ) + a (n-2) + 3*(a (n-3) : ℚ) +
      3*(a (n-4) : ℚ) - a (n-5) - 4*(a (n-6) : ℚ) - 4*(a (n-7) : ℚ) -
      a (n-8) + 3*(a (n-9) : ℚ) + 3*(a (n-10) : ℚ) + a (n-11) - a (n-12) - a (n-13) := by
    linarith
  exact_mod_cast rational


end A387171

namespace A387171

open A387171Model PowerSeries

def recurrenceRhs (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  -f (n-1) + f (n-2) + 3*f (n-3) + 3*f (n-4) - f (n-5) -
    4*f (n-6) - 4*f (n-7) - f (n-8) + 3*f (n-9) + 3*f (n-10) +
      f (n-11) - f (n-12) - f (n-13)

private theorem closedForm_shift (r t : ℕ) :
    closedForm (r+12*t) =
      let z : ℚ := (r : ℚ)+12*t
      (-5 : ℚ) + 1421*z/144 - 35*z^2/6 + 139*z^3/144 -
        (((r/4 : ℕ) : ℚ)+3*t)/4 +
        (-1+2*z/3)*(((r/3 : ℕ) : ℚ)+4*t) +
        (-27/8+29*z/8-3*z^2/4)*(((r/2 : ℕ) : ℚ)+6*t) -
        ((((r+1)/4 : ℕ) : ℚ)+3*t)/4 +
        (-2/3+z/3)*((((r+1)/3 : ℕ) : ℚ)+4*t) := by
  unfold closedForm
  rw [show (r+12*t)/4 = r/4+3*t by omega,
    show (r+12*t)/3 = r/3+4*t by omega,
    show (r+12*t)/2 = r/2+6*t by omega,
    show (r+12*t+1)/4 = (r+1)/4+3*t by omega,
    show (r+12*t+1)/3 = (r+1)/3+4*t by omega]
  push_cast
  rfl

set_option maxHeartbeats 0 in
theorem closedForm_recurrence (n : ℕ) (hn : 14 ≤ n) :
    closedForm n = recurrenceRhs closedForm n := by
  let r := (n-14)%12
  let t := (n-14)/12
  have low : r < 12 := by dsimp [r]; omega
  have form : n = 14+r+12*t := by dsimp [r,t]; omega
  rw [form, recurrenceRhs]
  have move (j : ℕ) (hj : j ≤ 13) : 14+r+12*t-j = (14+r-j)+12*t := by omega
  rw [move 1 (by decide), move 2 (by decide), move 3 (by decide), move 4 (by decide),
    move 5 (by decide), move 6 (by decide), move 7 (by decide), move 8 (by decide),
    move 9 (by decide), move 10 (by decide), move 11 (by decide), move 12 (by decide),
    move 13 (by decide)]
  simp only [closedForm_shift]
  clear_value r t
  interval_cases r <;> norm_num <;> ring

private theorem gapCount3_eval (n : ℕ) :
    ((gaps3 n).card : ℚ) = if 6 ≤ n then (weightCount [3,2,1] (n-6) : ℚ) else 0 := by
  rw [← coeff_gaps3, coeff_X_pow_mul']
  split
  · rw [coeff_geometricProduct]
  · rfl

private theorem gapCount4_eval (n : ℕ) :
    ((gaps4 n).card : ℚ) = if 10 ≤ n then (weightCount [4,3,2,1] (n-10) : ℚ) else 0 := by
  rw [← coeff_gaps4, coeff_X_pow_mul']
  split
  · rw [coeff_geometricProduct]
  · rfl

private theorem a_eval (n : ℕ) :
    (a n : ℚ) =
      (if 10 ≤ n then (weightCount [4,3,2,1] (n-10) : ℚ) else 0) +
      ((n-1 : ℕ) : ℚ)*(if 6 ≤ n then (weightCount [3,2,1] (n-6) : ℚ) else 0) +
      (splitContribution n : ℚ) := by
  rw [a_eq_family_counts, card_stripFamily, card_distinctParts4, card_parallelFamily,
    card_distinctParts3]
  unfold splitContribution
  push_cast
  rw [gapCount3_eval, gapCount4_eval]
  ring

private theorem a_initial (n : ℕ) (pos : 1 ≤ n) (small : n < 14) :
    (a n : ℚ) = closedForm n := by
  have c1 : (splitContribution 1 : ℚ) = 0 := by
    calc
      _ = 4*(0 : ℚ)^3-9/2*(0 : ℚ)^2+(0 : ℚ)/2 := splitContribution_odd 0
      _ = _ := by norm_num
  have c2 : (splitContribution 2 : ℚ) = 0 := by
    calc
      _ = 4*(0 : ℚ)^3-0 := splitContribution_even 0
      _ = _ := by norm_num
  have c3 : (splitContribution 3 : ℚ) = 0 := by
    calc
      _ = 4*(1 : ℚ)^3-9/2*(1 : ℚ)^2+(1 : ℚ)/2 := splitContribution_odd 1
      _ = _ := by norm_num
  have c4 : (splitContribution 4 : ℚ) = 3 := by
    calc
      _ = 4*(1 : ℚ)^3-1 := splitContribution_even 1
      _ = _ := by norm_num
  have c5 : (splitContribution 5 : ℚ) = 15 := by
    calc
      _ = 4*(2 : ℚ)^3-9/2*(2 : ℚ)^2+(2 : ℚ)/2 := splitContribution_odd 2
      _ = _ := by norm_num
  have c6 : (splitContribution 6 : ℚ) = 30 := by
    calc
      _ = 4*(2 : ℚ)^3-2 := splitContribution_even 2
      _ = _ := by norm_num
  have c7 : (splitContribution 7 : ℚ) = 69 := by
    calc
      _ = 4*(3 : ℚ)^3-9/2*(3 : ℚ)^2+(3 : ℚ)/2 := splitContribution_odd 3
      _ = _ := by norm_num
  have c8 : (splitContribution 8 : ℚ) = 105 := by
    calc
      _ = 4*(3 : ℚ)^3-3 := splitContribution_even 3
      _ = _ := by norm_num
  have c9 : (splitContribution 9 : ℚ) = 186 := by
    calc
      _ = 4*(4 : ℚ)^3-9/2*(4 : ℚ)^2+(4 : ℚ)/2 := splitContribution_odd 4
      _ = _ := by norm_num
  have c10 : (splitContribution 10 : ℚ) = 252 := by
    calc
      _ = 4*(4 : ℚ)^3-4 := splitContribution_even 4
      _ = _ := by norm_num
  have c11 : (splitContribution 11 : ℚ) = 390 := by
    calc
      _ = 4*(5 : ℚ)^3-9/2*(5 : ℚ)^2+(5 : ℚ)/2 := splitContribution_odd 5
      _ = _ := by norm_num
  have c12 : (splitContribution 12 : ℚ) = 495 := by
    calc
      _ = 4*(5 : ℚ)^3-5 := splitContribution_even 5
      _ = _ := by norm_num
  have c13 : (splitContribution 13 : ℚ) = 705 := by
    calc
      _ = 4*(6 : ℚ)^3-9/2*(6 : ℚ)^2+(6 : ℚ)/2 := splitContribution_odd 6
      _ = _ := by norm_num
  interval_cases n <;> simp only [a_eval, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] <;> decide +kernel

theorem floor_formula (n : ℕ) (positive : 1 ≤ n) : (a n : ℚ) = closedForm n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 14
    · exact a_initial n positive small
    have large : 14 ≤ n := by omega
    have earlier (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 13) :
        (a (n-j) : ℚ) = closedForm (n-j) :=
      ih _ (by omega) (by omega)
    have recurrence : (a n : ℚ) = recurrenceRhs (fun k => (a k : ℚ)) n := by
      unfold recurrenceRhs
      have lifted := congrArg (fun x : ℤ => (x : ℚ)) (ordinary_recurrence n large)
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul,
        Int.cast_ofNat] using lifted
    rw [recurrence, closedForm_recurrence n large, recurrenceRhs, recurrenceRhs]
    simp only [earlier 1 (by decide) (by decide), earlier 2 (by decide) (by decide),
      earlier 3 (by decide) (by decide), earlier 4 (by decide) (by decide),
      earlier 5 (by decide) (by decide), earlier 6 (by decide) (by decide),
      earlier 7 (by decide) (by decide), earlier 8 (by decide) (by decide),
      earlier 9 (by decide) (by decide), earlier 10 (by decide) (by decide),
      earlier 11 (by decide) (by decide), earlier 12 (by decide) (by decide),
      earlier 13 (by decide) (by decide)]

private theorem floor_sparse (n : ℕ) (positive : 1 ≤ n) :
    closedForm (6*n+3) =
      closedForm (6*n-3)-3*closedForm (6*n-1)+3*closedForm (6*n+1)+30 := by
  obtain ⟨t, odd | even⟩ : ∃ t : ℕ, n = 2*t+1 ∨ n = 2*t+2 := by
    refine ⟨(n-1)/2, ?_⟩
    omega
  · rw [odd, show 6*(2*t+1)+3 = 9+12*t by omega,
      show 6*(2*t+1)-3 = 3+12*t by omega,
      show 6*(2*t+1)-1 = 5+12*t by omega,
      show 6*(2*t+1)+1 = 7+12*t by omega]
    simp only [closedForm_shift]
    norm_num
    ring
  · rw [even, show 6*(2*t+2)+3 = 15+12*t by omega,
      show 6*(2*t+2)-3 = 9+12*t by omega,
      show 6*(2*t+2)-1 = 11+12*t by omega,
      show 6*(2*t+2)+1 = 13+12*t by omega]
    simp only [closedForm_shift]
    norm_num
    ring

theorem sparse_recurrence (n : ℕ) (positive : 1 ≤ n) :
    (a (6*n+3) : ℤ) =
      (a (6*n-3) : ℤ) - 3*(a (6*n-1) : ℤ) + 3*(a (6*n+1) : ℤ) + 30 := by
  have h := floor_sparse n positive
  rw [← floor_formula _ (by omega : 1 ≤ 6*n+3),
    ← floor_formula _ (by omega : 1 ≤ 6*n-3),
    ← floor_formula _ (by omega : 1 ≤ 6*n-1),
    ← floor_formula _ (by omega : 1 ≤ 6*n+1)] at h
  exact_mod_cast h


end A387171

namespace A387171
open A387171Model Filter
open scoped Topology

private theorem tendsto_inv_side :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private noncomputable def floorRatio (d c n : ℕ) : ℝ := (((n+c)/d : ℕ) : ℝ)/(n : ℝ)

private theorem floorRatio_limit (d c : ℕ) (dpos : 0 < d) :
    Tendsto (floorRatio d c) atTop (𝓝 (1/(d : ℝ))) := by
  have err : Tendsto (fun n : ℕ => (((n+c)%d : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n : ℕ => (d : ℝ)/(n : ℝ))
    · intro n
      positivity
    · intro n
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.mod_lt (n+c) dpos).le
    · simpa [div_eq_mul_inv] using tendsto_inv_side.const_mul (d : ℝ)
  have offset : Tendsto (fun n : ℕ => (c : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_side.const_mul (c : ℝ)
  have one : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun n : ℕ =>
      (1+(c : ℝ)/(n : ℝ)-(((n+c)%d : ℕ) : ℝ)/(n : ℝ))/(d : ℝ))
      atTop (𝓝 (1/(d : ℝ))) := by
    simpa using ((one.add offset).sub err).div_const (d : ℝ)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt dpos)
  have mass := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div (n+c) d)
  push_cast at mass
  unfold floorRatio
  field_simp
  linarith

private noncomputable def normalizedGrowth (v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (u, f40, f30, f20, f41, f31) := v
  (144/85) * (-5*u^3 + 1421/144*u^2 - 35/6*u + 139/144 -
    f40*u^2/4 + (-u^2+2/3*u)*f30 + (-27/8*u^2+29/8*u-3/4)*f20 -
    f41*u^2/4 + (-2/3*u^2+u/3)*f31)

theorem floor_normalized_limit :
    Tendsto (fun n : ℕ => (closedForm n : ℝ)/((85/144 : ℝ)*(n : ℝ)^3)) atTop (𝓝 1) := by
  have coordinates := tendsto_inv_side.prodMk_nhds
    ((floorRatio_limit 4 0 (by decide)).prodMk_nhds
      ((floorRatio_limit 3 0 (by decide)).prodMk_nhds
        ((floorRatio_limit 2 0 (by decide)).prodMk_nhds
          ((floorRatio_limit 4 1 (by decide)).prodMk_nhds (floorRatio_limit 3 1 (by decide))))))
  have cont : Continuous normalizedGrowth := by
    unfold normalizedGrowth
    fun_prop
  have approach := (cont.tendsto (0, 1/4, 1/3, 1/2, 1/4, 1/3)).comp coordinates
  have atLimit : normalizedGrowth (0, 1/4, 1/3, 1/2, 1/4, 1/3) = 1 := by
    norm_num [normalizedGrowth]
  rw [atLimit] at approach
  apply approach.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [Function.comp_apply, normalizedGrowth, floorRatio, closedForm]
  push_cast
  field_simp
  ring

theorem leading_asymptotic_of_floor (floor : ∀ n ≥ 1, (a n : ℚ) = closedForm n) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n => (85/144 : ℝ) * (n : ℝ)^3) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have positive : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  · apply floor_normalized_limit.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have eq : (a n : ℝ) = (closedForm n : ℝ) := by exact_mod_cast floor n hn
    exact congrArg (fun x : ℝ => x/((85/144 : ℝ)*(n : ℝ)^3)) eq.symm


end A387171

namespace A387171

open A387171Model

private theorem merged_shapes_eq (n : ℕ) :
    (letI := Classical.decPred (OMA.S_oeis_a387171.CanFillSquare n)
     ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).powersetCard 4).filter
       (fun S => (∀ r ∈ S, r.1 ≤ r.2) ∧ OMA.S_oeis_a387171.CanFillSquare n S)) =
      tilingShapeSets n := by
  classical
  ext s
  simp only [Finset.mem_filter, Finset.mem_powersetCard, tilingShapeSets,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, hcard⟩, _, p, hf, hs, hc⟩
    let q (i : Fin 4) : Placement n :=
      ((⟨(p i).x, by have := hf i; omega⟩, ⟨(p i).y, by have := hf i; omega⟩),
       (⟨(p i).w - 1, by have := hf i; omega⟩, ⟨(p i).h - 1, by have := hf i; omega⟩))
    have hsize (i : Fin 4) :
        (q i).2.1.val + 1 = (p i).w ∧ (q i).2.2.val + 1 = (p i).h := by
      have := hf i
      dsimp [q]
      omega
    have hshape : shapeSet q = s := by
      simpa only [shapeSet, shape, OMA.S_oeis_a387171.normRect, hsize] using hs
    refine ⟨q, ⟨fun i => ?_, hshape ▸ hcard, (exactCover_iff_card q).mp ?_⟩, hshape⟩
    · simpa only [fits, hsize] using ⟨(hf i).2.2.1, (hf i).2.2.2⟩
    · intro c
      simpa only [covers, hsize, Fin.le_def] using hc c.1 c.1.isLt c.2 c.2.isLt
  · rintro ⟨p, ⟨hf, hcard, hc⟩, rfl⟩
    let q (i : Fin 4) : OMA.S_oeis_a387171.PlacedRect :=
      ⟨(p i).1.1.val, (p i).1.2.val, (p i).2.1.val + 1, (p i).2.2.val + 1⟩
    refine ⟨⟨?_, hcard⟩, ?_, q, ?_, rfl, ?_⟩
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      simp only [Finset.mem_product, Finset.mem_Icc, shape]
      have := hf i
      unfold fits at this
      omega
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact min_le_max
    · intro i
      exact ⟨by simp [q], by simp [q], (hf i).1, (hf i).2⟩
    · intro u hu v hv
      exact (exactCover_iff_card p).mpr hc (⟨u, hu⟩, ⟨v, hv⟩)

theorem merged_count (n : ℕ) : OMA.S_oeis_a387171.a387171 n = a n := by
  unfold OMA.S_oeis_a387171.a387171
  rw [a_eq_card, merged_shapes_eq]

end A387171

theorem OMA.solution : type_of% @OMA.S_oeis_a387171.main := by
  simp only [A387171.merged_count]
  refine ⟨?_, A387171.ordinary_recurrence, ?_, A387171.sparse_recurrence, ?_⟩
  · intro n hn
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast]
    rw [A387171.floor_formula n hn]
    unfold A387171Model.closedForm
    ring
  · apply PowerSeries.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    have hmap : PowerSeries.map (Int.castRingHom ℚ)
        (PowerSeries.mk fun n => (A387171Model.a n : ℤ)) = A387171Model.generatingFunction := by
      ext n
      simp [A387171Model.generatingFunction]
    simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, PowerSeries.map_X,
      hmap, A387171Model.denominator, A387171Model.numerator] using A387171.generating_function
  · have hzero : ∀ᶠ n : ℕ in Filter.atTop, (85 / 144 : ℝ) * (n : ℝ) ^ 3 ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have h : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have h := (Asymptotics.isEquivalent_iff_tendsto_one hzero).mp
      (A387171.leading_asymptotic_of_floor A387171.floor_formula)
    change Filter.Tendsto
      (fun n : ℕ => (A387171Model.a n : ℝ) / ((85 / 144 : ℝ) * (n : ℝ) ^ 3))
      Filter.atTop (nhds 1) at h
    simpa only [div_mul_eq_mul_div] using h

