import OMAStatements.S_mo_508907

namespace MO508907

open OMA.S_mo_508907

theorem step_card {n : ℕ} {x y : Cube n} (h : Step x y) :
    y.card = x.card + 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  exact Finset.card_insert_of_notMem hi

theorem card_cotransverse {m n : ℕ} {f : Cube m → Cube n} (h : Cotransverse f)
    (x : Cube m) : (f x).card = (f ∅).card + x.card := by
  induction x using Finset.induction_on with
  | empty => simp
  | insert i x hi ih =>
    rw [step_card (h.2 x (insert i x) ⟨i, hi, rfl⟩), ih, Finset.card_insert_of_notMem hi, Nat.add_assoc]

theorem cotransverse_dim {m n : ℕ} {f : Cube m → Cube n} (h : Cotransverse f) : m ≤ n := by
  have hc := Finset.card_le_univ (f Finset.univ)
  rw [card_cotransverse h, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem card_cotransverse_endo {n : ℕ} {f : Cube n → Cube n} (h : Cotransverse f)
    (x : Cube n) : (f x).card = x.card := by
  have hc := Finset.card_le_univ (f Finset.univ)
  rw [card_cotransverse h, Finset.card_univ, Fintype.card_fin] at hc
  have he : (f ∅).card = 0 := by omega
  rw [card_cotransverse h, he, zero_add]

theorem generated_dim {m n : ℕ} {f : Cube m → Cube n} (h : Generated f) : m ≤ n := by
  induction h with
  | identity => exact le_rfl
  | preWide hw _ ih => exact (cotransverse_dim hw.1).trans ih
  | preSymm _ _ ih => exact ih

theorem symmetry_of_injective_atoms {n : ℕ} {f : Cube n → Cube n}
    (h : Cotransverse f) (hi : Function.Injective (fun i : Fin n => f {i})) :
    ∃ σ : Equiv.Perm (Fin n), f = symmetry σ := by
  have hs (i : Fin n) : ∃ j, f {i} = {j} :=
    Finset.card_eq_one.mp (by simpa using card_cotransverse_endo h {i})
  let e (i : Fin n) := Classical.choose (hs i)
  have he (i : Fin n) : f {i} = {e i} := Classical.choose_spec (hs i)
  have heinj : Function.Injective e := by
    intro i j hij
    have hh : f {i} = f {j} := by rw [he i, he j, hij]
    exact hi hh
  let σ := Equiv.ofBijective e ((Finite.injective_iff_bijective).mp heinj)
  refine ⟨σ, funext fun x => ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [symmetry, Finset.card_map, card_cotransverse_endo h])
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
  have hm := h.1.monotone (Finset.singleton_subset_iff.mpr hi)
  have he' : e i ∈ f {i} := by rw [he]; exact Finset.mem_singleton_self _
  exact hm he'

theorem injective_cotransverse_symmetry {n : ℕ} {f : Cube n → Cube n}
    (h : Cotransverse f) (hi : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), f = symmetry σ :=
  symmetry_of_injective_atoms h (fun _ _ he => Finset.singleton_inj.mp (hi he))

@[simp] theorem symmetry_refl {n : ℕ} (x : Cube n) :
    symmetry (Equiv.refl (Fin n)) x = x := by simp [symmetry]

theorem symmetry_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : Cube n) :
    symmetry τ (symmetry σ x) = symmetry (σ.trans τ) x := by
  rw [symmetry, symmetry, Finset.map_map]
  rfl

theorem symmetry_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (symmetry σ) :=
  Finset.map_injective _

/-- A possible first noninjective factor must identify only pairs identified by
the target, up to permutations before that factor. -/
def AllRefinementsInjective {m n : ℕ} (f : Cube m → Cube n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (g : Cube m → Cube m), Wide g →
    (∀ x y, g x = g y → f (symmetry σ x) = f (symmetry σ y)) → Function.Injective g

theorem refinement_cancel_symmetry {m n : ℕ} (τ : Equiv.Perm (Fin m)) {f : Cube m → Cube n}
    (h : AllRefinementsInjective (f ∘ symmetry τ)) : AllRefinementsInjective f := by
  intro σ g hg href
  apply h (σ.trans τ.symm) g hg
  intro x y he
  have hc (z : Cube m) : symmetry τ (symmetry (σ.trans τ.symm) z) = symmetry σ z := by
    rw [symmetry_trans, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
  simpa only [Function.comp_apply, hc] using href x y he

theorem generated_injective_of_refinements {m n : ℕ} {f : Cube m → Cube n}
    (hf : Generated f) (hn : m = n) (hr : AllRefinementsInjective f) : Function.Injective f := by
  induction hf with
  | identity => exact Function.injective_id
  | @preWide m k n g h hg hh ih =>
    have hmk : m = k := (cotransverse_dim hg.1).antisymm (hn.symm ▸ generated_dim hh)
    subst k
    subst n
    have hi : Function.Injective g := hr (Equiv.refl _) g hg (by
      intro x y he
      simp only [Function.comp_apply, symmetry_refl, he])
    obtain ⟨σ, rfl⟩ := injective_cotransverse_symmetry hg.1 hi
    exact (ih rfl (refinement_cancel_symmetry σ hr)).comp hi
  | preSymm σ _ ih =>
    exact (ih hn (refinement_cancel_symmetry σ hr)).comp (symmetry_injective σ)

end MO508907

namespace MO508907

open OMA.S_mo_508907

/-- All four-cube vertices in bit-mask order. -/
def vertices : List (Cube 4) :=
  [∅, {0}, {1}, {0, 1}, {2}, {0, 2}, {1, 2}, {0, 1, 2},
    {3}, {0, 3}, {1, 3}, {0, 1, 3}, {2, 3}, {0, 2, 3}, {1, 2, 3}, Finset.univ]

theorem mem_vertices (x : Cube 4) : x ∈ vertices := by
  revert x
  decide +kernel

abbrev Table := List (Cube 4 × Cube 4)

/-- Extend an assignment on the tail of the vertex list. -/
def extendTables (x : Cube 4) (ts : List Table) : List Table :=
  ts.flatMap fun t =>
    vertices.filterMap fun y =>
      if y.card = x.card && t.all (fun p => !(decide (x ⊆ p.1)) || decide (y ⊆ p.2))
      then some ((x,y) :: t) else none

def tablesFrom : List (Cube 4) → List Table → List Table
  | [], ts => ts
  | x :: xs, ts => extendTables x (tablesFrom xs ts)

def tables (xs : List (Cube 4)) : List Table := tablesFrom xs [[]]

theorem tablesFrom_append (xs ys : List (Cube 4)) (ts : List Table) :
    tablesFrom (xs ++ ys) ts = tablesFrom xs (tablesFrom ys ts) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, tablesFrom, ih]

theorem tablesFrom_flatMap (xs : List (Cube 4)) (ts : List Table) :
    tablesFrom xs ts = ts.flatMap (fun t => tablesFrom xs [t]) := by
  induction xs with
  | nil => simp [tablesFrom]
  | cons x xs ih => simp only [tablesFrom, ih, extendTables, List.flatMap_assoc]

theorem graph_mem_tables (g : Cube 4 → Cube 4)
    (hc : Cotransverse g) (xs : List (Cube 4)) :
    xs.map (fun x => (x,g x)) ∈ tables xs := by
  induction xs with
  | nil => simp [tables, tablesFrom]
  | cons x xs ih =>
    simp only [tables, tablesFrom, extendTables, List.mem_flatMap, List.mem_filterMap, List.map_cons]
    refine ⟨_, ih, g x, mem_vertices _, ?_⟩
    rw [if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq, card_cotransverse_endo hc, true_and, List.all_eq_true]
    rintro _ ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    by_cases h : x ⊆ a
    · simp [h, hc.1.monotone h]
    · simp [h]

def readTable (t : Table) (x : Cube 4) : Cube 4 :=
  ((t.find? (fun p => p.1 == x)).map Prod.snd).getD ∅

theorem readTable_graph (g : Cube 4 → Cube 4) (xs : List (Cube 4)) {x : Cube 4}
    (hx : x ∈ xs) : readTable (xs.map (fun x => (x,g x))) x = g x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp [readTable]
    · simpa [readTable, h] using ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

/-- The order on the two added coordinates must agree with the input order
whenever the two middle vertices have distinct images. -/
def squareOrder (t : Table) (base : Cube 4) (i j : Fin 4) : Bool :=
  if i < j ∧ i ∉ base ∧ j ∉ base then
    let a := readTable t (insert i base)
    let b := readTable t (insert j base)
    let c := readTable t base
    a == b || decide (∀ u ∈ a \ c, ∀ v ∈ b \ c, u < v)
  else true

def squareOrders (t : Table) : Bool :=
  vertices.all fun base => (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    squareOrder t base i j

def witness (x : Cube 4) : Cube 4 :=
  readTable (vertices.zip [∅, {0}, {0}, {0, 1}, {0}, {0, 1}, {0, 2}, {0, 1, 2},
    {0}, {0, 2}, {0, 1}, {0, 1, 2}, {0, 2}, {0, 1, 2}, {0, 1, 2}, Finset.univ]) x

theorem witness_cotransverse : Cotransverse witness := by
  constructor
  · intro x y
    revert x y
    decide +kernel
  · intro x y
    revert x y
    unfold Step
    decide +kernel

theorem witness_not_injective : ¬ Function.Injective witness := by
  intro hi
  have he : witness {0} = witness {1} := by decide +kernel
  have h := hi he
  revert h
  decide +kernel

end MO508907

namespace MO508907

open OMA.S_mo_508907

theorem cube2_same_rank (x y : Cube 2) (h : x.card = y.card) :
    x = y ∨ (x = {0} ∧ y = {1}) ∨ (x = {1} ∧ y = {0}) := by
  revert x y
  decide +kernel

theorem wide_square {g : Cube 4 → Cube 4} (hg : Wide g)
    {base : Cube 4} {i j : Fin 4} (hij : i < j) (hi : i ∉ base) (hj : j ∉ base) :
    g (insert i base) = g (insert j base) ∨
      ∀ a ∈ g (insert i base) \ g base, ∀ b ∈ g (insert j base) \ g base, a < b := by
  by_cases he : g (insert i base) = g (insert j base)
  · exact Or.inl he
  right
  let e : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![i,j] (by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all)
  let δ (x : Cube 2) : Cube 4 := base ∪ x.map e.toEmbedding
  have hd : Disjoint base (Finset.univ.map e.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hb
    fin_cases k
    · exact hi ha
    · exact hj ha
  have hm (x : Cube 2) : Disjoint base (x.map e.toEmbedding) :=
    hd.mono_right (Finset.map_subset_map.mpr (Finset.subset_univ _))
  have h0 : δ ∅ = base := by simp [δ]
  have h1 : δ {0} = insert i base := by
    change base ∪ ({i} : Finset (Fin 4)) = _
    apply Finset.union_singleton
  have h2 : δ {1} = insert j base := by
    change base ∪ ({j} : Finset (Fin 4)) = _
    apply Finset.union_singleton
  have hcard (x : Cube 2) : (g (δ x)).card = base.card + x.card := by
    rw [card_cotransverse_endo hg.1]
    exact (Finset.card_union_of_disjoint (hm x)).trans (by rw [Finset.card_map])
  have hinj : Function.Injective (g ∘ δ) := by
    intro x y h
    change g (δ x) = g (δ y) at h
    have hc : x.card = y.card := by
      have hh := congrArg Finset.card h
      rw [hcard, hcard] at hh
      omega
    rcases cube2_same_rank x y hc with eq | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact eq
    · exact (he (by rwa [h1,h2] at h)).elim
    · exact (he (by rw [h2,h1] at h; exact h.symm)).elim
  obtain ⟨e', c, _, hface⟩ := hg.2 2 δ ⟨e,base,hd,fun _ => rfl⟩ hinj
  have hc : g base = c := by simpa [h0] using hface ∅
  have hx : g (insert i base) = c ∪ {e' 0} := by
    simpa [h1] using hface {0}
  have hy : g (insert j base) = c ∪ {e' 1} := by
    simpa [h2] using hface {1}
  intro a ha b hb
  rw [hc,hx] at ha
  rw [hc,hy] at hb
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp ha).1 with hca | hsa
  · exact ((Finset.mem_sdiff.mp ha).2 hca).elim
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hb).1 with hcb | hsb
  · exact ((Finset.mem_sdiff.mp hb).2 hcb).elim
  rw [Finset.mem_singleton.mp hsa, Finset.mem_singleton.mp hsb]
  exact e'.strictMono (by decide)

end MO508907

namespace MO508907

open OMA.S_mo_508907

def permutations4 : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1],
    [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2],
    [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
    [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0],
    [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1],
    [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

theorem ofFn_mem_permutations4 (σ : Equiv.Perm (Fin 4)) :
    List.ofFn σ ∈ permutations4 := by
  suffices h : ∀ f : Fin 4 → Fin 4, Function.Injective f → List.ofFn f ∈ permutations4 from
    h σ σ.injective
  unfold Function.Injective
  decide +kernel

def mapBy (p : List (Fin 4)) (x : Cube 4) : Cube 4 :=
  x.image fun i => p[i.val]?.getD 0

theorem mapBy_ofFn (σ : Equiv.Perm (Fin 4)) (x : Cube 4) :
    mapBy (List.ofFn σ) x = symmetry σ x := by
  unfold mapBy symmetry
  rw [Finset.map_eq_image]
  apply Finset.image_congr
  intro i _
  simp only [List.getElem?_ofFn, Fin.isLt, dif_pos, Option.getD_some]
  rfl

def edges : List (Cube 4) := [{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]

def separates (t : Table) (p : List (Fin 4)) : Bool :=
  edges.all fun x => edges.all fun y =>
    readTable t x != readTable t y || witness (mapBy p x) == witness (mapBy p y)

def lowVertices : List (Cube 4) := vertices.filter (fun x => x.card ≤ 2)
def squareBases : List (Cube 4) := vertices.filter (fun x => x.card ≤ 1)
def atoms : List (Cube 4) := [{0}, {1}, {2}, {3}]

def lowOrders (t : Table) : Bool :=
  squareBases.all fun base => (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    squareOrder t base i j

def triangles : List (Cube 4 × Cube 4 × Cube 4) :=
  [({0,1},{0,2},{1,2}), ({0,1},{0,3},{1,3}), ({0,2},{0,3},{2,3}), ({1,2},{1,3},{2,3})]

def triangleBounds (t : Table) : Bool :=
  triangles.all fun (a,b,c) => decide ((readTable t a ∪ readTable t b ∪ readTable t c).card ≤ 3)

def passes (t : Table) : Bool :=
  (atoms.map (readTable t)).Nodup || !lowOrders t || !triangleBounds t ||
    !(permutations4.any (separates t))

theorem mem_low {x : Cube 4} (h : x.card ≤ 2) : x ∈ lowVertices :=
  List.mem_filter.mpr ⟨mem_vertices _, decide_eq_true h⟩

theorem mem_atoms (i : Fin 4) : ({i} : Cube 4) ∈ atoms := by
  revert i
  decide +kernel

theorem graph_lowOrders {g : Cube 4 → Cube 4} (hg : Wide g) :
    lowOrders (lowVertices.map (fun x => (x,g x))) = true := by
  simp only [lowOrders, List.all_eq_true]
  intro base hb i _ j _
  unfold squareOrder
  split
  next h =>
    have hc : base.card ≤ 1 := of_decide_eq_true (List.mem_filter.mp hb).2
    have hi : (insert i base).card ≤ 2 := by rw [Finset.card_insert_of_notMem h.2.1]; omega
    have hj : (insert j base).card ≤ 2 := by rw [Finset.card_insert_of_notMem h.2.2]; omega
    simp only [readTable_graph g lowVertices (mem_low hi), readTable_graph g lowVertices (mem_low hj),
      readTable_graph g lowVertices (mem_low (hc.trans (by decide))), Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    exact wide_square hg h.1 h.2.1 h.2.2
  next => rfl

theorem triangle_small : ∀ a b c : Cube 4, (a,b,c) ∈ triangles →
    a.card ≤ 2 ∧ b.card ≤ 2 ∧ c.card ≤ 2 ∧ (a ∪ b ∪ c).card ≤ 3 := by decide +kernel

theorem graph_triangleBounds {g : Cube 4 → Cube 4} (hg : Cotransverse g) :
    triangleBounds (lowVertices.map (fun x => (x,g x))) = true := by
  simp only [triangleBounds, List.all_eq_true]
  rintro ⟨a,b,c⟩ habc
  obtain ⟨ha,hb,hc,hu⟩ := triangle_small a b c habc
  simp only [readTable_graph g lowVertices (mem_low ha), readTable_graph g lowVertices (mem_low hb),
    readTable_graph g lowVertices (mem_low hc), decide_eq_true_eq]
  have hsub : g a ∪ g b ∪ g c ⊆ g (a ∪ b ∪ c) :=
    Finset.union_subset
      (Finset.union_subset
        (hg.1.monotone (Finset.subset_union_left.trans Finset.subset_union_left))
        (hg.1.monotone (Finset.subset_union_right.trans Finset.subset_union_left)))
      (hg.1.monotone Finset.subset_union_right)
  refine (Finset.card_le_card hsub).trans ?_
  rwa [card_cotransverse_endo hg]

def headVertices := lowVertices.take 9
def tailVertices := lowVertices.drop 9
def shards := tables tailVertices
def checkShard (i : ℕ) : Bool :=
  (tablesFrom headVertices [shards[i]?.getD []]).all passes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard0 : checkShard 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard1 : checkShard 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard2 : checkShard 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard3 : checkShard 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard4 : checkShard 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard5 : checkShard 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard6 : checkShard 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard7 : checkShard 7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard8 : checkShard 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard9 : checkShard 9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard10 : checkShard 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard11 : checkShard 11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard12 : checkShard 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard13 : checkShard 13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard14 : checkShard 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard15 : checkShard 15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard16 : checkShard 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard17 : checkShard 17 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard18 : checkShard 18 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard19 : checkShard 19 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard20 : checkShard 20 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard21 : checkShard 21 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard22 : checkShard 22 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard23 : checkShard 23 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard24 : checkShard 24 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard25 : checkShard 25 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard26 : checkShard 26 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard27 : checkShard 27 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard28 : checkShard 28 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard29 : checkShard 29 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard30 : checkShard 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard31 : checkShard 31 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard32 : checkShard 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard33 : checkShard 33 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard34 : checkShard 34 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem shard35 : checkShard 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem all_shards (i : ℕ) (hi : i < 36) : checkShard i = true := by
  interval_cases i <;> simp only [
    shard0, shard1, shard2, shard3, shard4, shard5, shard6, shard7,
    shard8, shard9, shard10, shard11, shard12, shard13, shard14, shard15,
    shard16, shard17, shard18, shard19, shard20, shard21, shard22, shard23,
    shard24, shard25, shard26, shard27, shard28, shard29, shard30, shard31,
    shard32, shard33, shard34, shard35]

theorem finite_certificate : (tables lowVertices).all passes = true := by
  have hlen : shards.length = 36 := by decide +kernel
  have hsplit : tables lowVertices = tablesFrom headVertices shards := by
    rw [tables, ← List.take_append_drop 9 lowVertices, tablesFrom_append]
    rfl
  rw [hsplit, tablesFrom_flatMap, List.all_flatMap]
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ht
  have hc := all_shards i (hlen ▸ hi)
  simpa only [checkShard, List.getElem?_eq_getElem hi, Option.getD_some, he] using hc

theorem edges_small : ∀ x ∈ edges, x.card ≤ 2 := by decide +kernel

theorem graph_separates {g : Cube 4 → Cube 4} (σ : Equiv.Perm (Fin 4))
    (h : ∀ x y, g x = g y → witness (symmetry σ x) = witness (symmetry σ y)) :
    separates (lowVertices.map (fun x => (x,g x))) (List.ofFn σ) = true := by
  simp only [separates, List.all_eq_true]
  intro x hx y hy
  simp only [readTable_graph g lowVertices (mem_low (edges_small x hx)),
    readTable_graph g lowVertices (mem_low (edges_small y hy)),
    mapBy_ofFn, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  exact or_iff_not_imp_left.mpr (fun he => h x y (not_ne_iff.mp he))

theorem witness_refinements : AllRefinementsInjective witness := by
  intro σ g hg h
  let t := lowVertices.map (fun x => (x,g x))
  have hm : t ∈ tables lowVertices := graph_mem_tables g hg.1 lowVertices
  have hp := List.all_eq_true.mp finite_certificate t hm
  have hs : lowOrders t = true := graph_lowOrders hg
  have ht : triangleBounds t = true := graph_triangleBounds hg.1
  have hf : permutations4.any (separates t) = true :=
    List.any_eq_true.mpr ⟨List.ofFn σ, ofFn_mem_permutations4 σ, graph_separates σ h⟩
  have hd : (atoms.map (readTable t)).Nodup := by simpa [passes, hs, ht, hf] using hp
  have hAtom (i : Fin 4) : readTable t {i} = g {i} :=
    readTable_graph _ _ (mem_low (by simp))
  have hinj : Function.Injective (fun i : Fin 4 => g {i}) := by
    intro i j he
    apply Finset.singleton_inj.mp
    exact List.inj_on_of_nodup_map hd (mem_atoms i) (mem_atoms j) (by rwa [hAtom,hAtom])
  obtain ⟨τ,rfl⟩ := symmetry_of_injective_atoms hg.1 hinj
  exact symmetry_injective τ

end MO508907

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508907.main) := by
  intro h
  exact MO508907.witness_not_injective (MO508907.generated_injective_of_refinements
    (h 4 4 MO508907.witness MO508907.witness_cotransverse) rfl MO508907.witness_refinements)
