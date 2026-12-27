import KWCover

/- Escape -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
def Escape (f : ℕ → Q E) :=
  ∀ n (r : Row E n), ∃ m : ℕ, ∀ᶠ t in 𝓝 r, ∀ j ≥ m, packQ t ≠ f j
theorem tailOpen {f : ℕ → Q E} (hf : Escape f) (k : ℕ) :
    IsOpen {q | ∀ j ≥ k, q ≠ f j} := by
  intro n
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  obtain ⟨m,hm⟩ := hf n r
  have ev : ∀ᶠ t in 𝓝 r, ∀ j ∈ range m, k ≤ j → packQ t ≠ f j := by
    apply (Finset.eventually_all _).mpr
    intro j _
    by_cases h : k ≤ j
    · have hne : row r ≠ (f j).val := by
        intro e
        exact hr j h (congrArg Q.mk e)
      have hx : ∀ᶠ t in 𝓝 r, row t ≠ (f j).val :=
        (isOpen_ne_fun rowC continuous_const).mem_nhds hne
      exact hx.mono fun t he _ eq => he (congrArg Q.val eq)
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [ev,hm] with t ht hu
  intro j hj
  rcases le_or_gt m j with h|h
  · exact hu j h
  · exact ht j (mem_range.mpr h) hj
theorem noEscape {K : Set (Q E)} (hc : IsCompact K) (f : ℕ → Q E)
    (hf : ∀ n, f n ∈ K) (he : Escape f) : False := by
  let U (k : ℕ) := {q | ∀ j ≥ k, q ≠ f j}
  have h : K ⊆ ⋃ k, U k := by
    rintro ⟨⟨_,n,r,rfl⟩⟩ _
    obtain ⟨m,hm⟩ := he n r
    exact Set.mem_iUnion.mpr ⟨m,hm.self_of_nhds⟩
  obtain ⟨i,hi⟩ := hc.elim_directed_cover U (tailOpen he) h
    (fun a b => ⟨max a b,fun _ h j hj => h j ((le_max_left _ _).trans hj),
      fun _ h j hj => h j ((le_max_right _ _).trans hj)⟩)
  exact hi (hf i) i le_rfl rfl
theorem compactBound {K : Set (Q E)} (hc : IsCompact K) :
    ∃ n, ∀ a ∈ K, cap n a.val.val := by
  by_contra! bad
  choose f hf hv using bad
  apply noEscape hc f hf
  intro n r
  obtain ⟨x,_⟩ := nonempty (row r)
  refine ⟨n,Eventually.of_forall fun t j hj e => hv j ?_⟩
  rw [← e]
  let v := Function.extend (Fin.castLE hj) (pos t) (fun _ => x)
  refine (count_iff _ _).mpr ⟨(row t).ok,v,?_⟩
  intro y hy
  obtain ⟨i,hi,_⟩ := atom_index t hy
  exact ⟨Fin.castLE hj i,by rw [show v (Fin.castLE hj i) = pos t i from
    (Fin.castLE_injective hj).extend_apply _ _ _,hi]⟩
def pool (K : Set (Q E)) := {x | ∃ a ∈ K, x ∈ S a.val}
theorem poolSeq {K : Set (Q E)} (hc : IsCompact K) (y : ℕ → E) (hy : ∀ j, y j ∈ pool K) :
    ∃ x, MapClusterPt x atTop y := by
  by_contra! bad
  have he (x : E) : ∃ U ∈ 𝓝 x, ∀ᶠ j in atTop, y j ∉ U := by
    have h := bad x
    rw [mapClusterPt_iff_frequently] at h
    push Not at h
    exact h
  choose U hu hu' using he
  choose f hf hv using hy
  apply noEscape hc f hf
  intro n r
  obtain ⟨m,hm⟩ := eventually_atTop.1 (eventually_all.mpr fun i => hu' (pos r i))
  refine ⟨m,?_⟩
  have ht : ∀ᶠ t in 𝓝 r, ∀ i, pos t i ∈ U (pos r i) :=
    eventually_all.mpr fun i => (((continuous_apply i).comp
      (continuous_fst.comp continuous_subtypeVal)).tendsto r) (hu _)
  filter_upwards [ht] with t ht
  intro j hj e
  have h : y j ∈ S (f j).val := hv j
  rw [← e] at h
  obtain ⟨i,hi,_⟩ := atom_index t h
  exact hm j hj i (hi ▸ ht i)
theorem compactPool {K : Set (Q E)} (hc : IsCompact K) :
    IsCompact (closure (pool K)) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro a ha
  choose y hy ht using fun j => Metric.mem_closure_iff.mp (ha j) _ (rad_pos j)
  obtain ⟨x,hx⟩ := poolSeq hc y hy
  obtain ⟨p,hp,h⟩ := hx.tendsto_subseq
  refine ⟨x,isClosed_closure.mem_of_tendsto h
    (Eventually.of_forall fun n => subset_closure (hy _)),p,hp,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hp.tendsto_atTop.eventually (rad_small (half_pos he)),
    Metric.tendsto_nhds.mp h _ (half_pos he)] with i hi hi'
  simp only [Function.comp_apply] at *
  linarith [dist_triangle (a (p i)) (y (p i)) x,ht (p i)]

end KW.R
end

/- Boxes -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
abbrev Data (B : Set E) (n : ℕ) := (Fin n → ↥B) × Weights n
def drow {B : Set E} {n : ℕ} (w : Data B n) := display (fun i => (w.1 i).val) w.2
theorem drowC {B : Set E} {n : ℕ} : Continuous (drow (B:=B) (n:=n)) :=
  displayC (x:=fun (u : Fin n → ↥B) i => (u i).val) (fun i => continuous_subtypeVal.comp (continuous_apply i))
theorem present {a : P E} {B : Set E} {n : ℕ} (h : cap n a.val) (hb : S a ⊆ B) :
    ∃ w : Data B n, row (drow w) = a := by
  obtain ⟨x,hx⟩ := cover_of_cap h
  obtain ⟨y,hy⟩ := nonempty a
  let v : Fin n → ↥B := fun i => if ht : x i ∈ B then ⟨x i,ht⟩ else ⟨y,hb hy⟩
  have hs : S a ⊆ Set.range (fun i => (v i).val) := by
    intro z hz
    obtain ⟨i,hi⟩ := hx z hz
    have t : x i ∈ B := hi ▸ hb hz
    exact ⟨i,by simp [v,t,hi,hb hz]⟩
  obtain ⟨w,hw⟩ := representing a _ hs
  exact ⟨(v,w),hw⟩
theorem boxCompact {B : Set E} (hb : IsCompact B) (n : ℕ) :
    IsCompact (Set.range (fun w : Data B n => packQ (drow w))) := by
  letI := isCompact_iff_compactSpace.mp hb
  have c : Continuous (packQ (E:=E) (n:=n)) := Continuous.mk fun _ hu => hu n
  exact isCompact_range (c.comp drowC)
theorem criterion (K : Set (Q E)) :
    IsCompact K ↔ IsCompact (Q.val '' K) ∧ (∃ n, ∀ a ∈ K, cap n a.val.val) ∧
      IsCompact (closure (pool K)) := by
  refine ⟨fun h => ⟨h.image QL,compactBound h,compactPool h⟩,?_⟩
  rintro ⟨h,⟨n,hn⟩,hp⟩
  have eq : Q.val ⁻¹' (Q.val '' K) = K := Set.preimage_image_eq _ (fun _ _ e => congrArg Q.mk e)
  have hc : IsClosed K := eq ▸ (h.isClosed.preimage QL)
  apply (boxCompact hp n).of_isClosed_subset hc
  intro a ha
  obtain ⟨w,hw⟩ := present (hn _ ha) (B:=closure (pool K))
    (fun x hx => subset_closure ⟨a,ha,hx⟩)
  exact ⟨w,congrArg Q.mk hw⟩
theorem boxed {p : X → P E} (hp : Continuous p) {B : Set E} (hb : IsCompact B)
    (n : ℕ) (hc : ∀ x, cap n (p x).val) (hs : ∀ x, S (p x) ⊆ B) :
    Continuous (fun x => Q.mk (p x)) := by
  let D := Set.range (fun w : Data B n => packQ (drow w))
  letI : CompactSpace (↥D) := isCompact_iff_compactSpace.mp (boxCompact hb n)
  let f : X → ↥D := fun x => ⟨⟨p x⟩,by
    obtain ⟨w,hw⟩ := present (hc x) (hs x)
    exact ⟨w,congrArg Q.mk hw⟩⟩
  have emb : IsClosedEmbedding (fun q : ↥D => q.val.val) :=
    (QL.comp continuous_subtypeVal).isClosedEmbedding
      (fun _ _ e => Subtype.ext (congrArg Q.mk e))
  have c : Continuous f := emb.isInducing.continuous_iff.mpr hp
  exact continuous_subtypeVal.comp c
def CompactFinal (X : Type v) [TopologicalSpace X] :=
  ∀ U : Set X, (∀ K : Set X, IsCompact K → IsOpen ((Subtype.val : ↥K → X) ⁻¹' U)) → IsOpen U
theorem promoteMap (f : X → Q E) (h : Continuous fun x => (f x).val)
    (hf : CompactFinal X) :
    Continuous f ↔ ∀ K : Set X, IsCompact K →
      (∃ n, ∀ a ∈ f '' K, cap n a.val.val) ∧ IsCompact (closure (pool (f '' K))) := by
  refine ⟨fun c K hc => ((criterion _).mp (hc.image c)).2,?_⟩
  intro loc
  apply Continuous.mk
  intro U hu
  apply hf
  intro K hc
  obtain ⟨⟨n,hn⟩,hb⟩ := loc K hc
  exact hu.preimage (boxed (h.comp continuous_subtypeVal) hb n
    (fun y : ↥K => hn _ ⟨y.val,y.property,rfl⟩)
    (fun y x hx => subset_closure ⟨_,⟨y.val,y.property,rfl⟩,hx⟩))

end KW.R
end

/- Stages -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] {n : ℕ}
abbrev PL (E : Type u) (n : ℕ) := {a : P E // cap n a.val}
abbrev PQ (E : Type u) (n : ℕ) := {a : Q E // cap n a.val.val}
def stageRow (r : Row E n) : PQ E n := ⟨packQ r,r,rfl⟩
theorem rowQ : Continuous (packQ (E:=E) (n:=n)) := Continuous.mk fun _ h => h n
theorem rowStage : Continuous (stageRow (E:=E) (n:=n)) := rowQ.subtype_mk _
theorem compactData (B : Set E) (hb : IsCompact B) (n : ℕ) : CompactSpace (Data B n) := by
  letI := isCompact_iff_compactSpace.mp hb
  infer_instance
theorem closedOn {D : Set (Q E)} (hd : IsClosed ((packQ (n:=n)) ⁻¹' D))
    {p : ℕ → P E} {a : P E} (hp : Tendsto p atTop (𝓝 a))
    (h : ∀ j, Q.mk (p j) ∈ D) (hn : ∀ j, cap n (p j).val)
    {B : Set E} (hb : IsCompact B) (hs : ∀ j, S (p j) ⊆ B) : Q.mk a ∈ D := by
  letI := compactData B hb n
  have c := ((hd.preimage (drowC (B:=B))).isCompact.image (rowC.comp drowC)).isClosed
  have h' (j) : p j ∈ (row ∘ drow) '' ((drow (B:=B) (n:=n)) ⁻¹' (packQ ⁻¹' D)) := by
    obtain ⟨w,hw⟩ := present (hn j) (hs j)
    exact ⟨w,show Q.mk (row (drow w)) ∈ D by rw [hw];exact h j,hw⟩
  obtain ⟨w,hw,e⟩ := c.mem_of_tendsto hp (Eventually.of_forall h')
  rw [←e];exact hw
theorem fixedQuotient (A : Set (PQ E n)) :
    IsClosed A ↔ IsClosed (stageRow ⁻¹' A) := by
  refine ⟨fun h => h.preimage rowStage,fun ha => ?_⟩
  let D := (Subtype.val : PQ E n → Q E) '' A
  have hd : IsClosed ((packQ (n:=n)) ⁻¹' D) := by
    have h : (packQ (n:=n)) ⁻¹' D = stageRow ⁻¹' A := by
      ext r
      change (∃ a ∈ A, a.val = (stageRow r).val) ↔ stageRow r ∈ A
      exact ⟨fun ⟨a,h,e⟩ => (Subtype.ext e : a = stageRow r) ▸ h,fun h => ⟨_,h,rfl⟩⟩
    rwa [h]
  have c : IsClosed D := by
    apply isOpen_compl_iff.mp
    intro m
    rw [Set.preimage_compl,isOpen_compl_iff]
    apply IsSeqClosed.isClosed
    intro u r hu ht
    let B (i : Fin m) := insert (pos r i) (Set.range fun j => pos (u j) i)
    have hb : IsCompact (⋃ i, B i) := isCompact_iUnion fun i =>
      ((((continuous_apply i).comp (continuous_fst.comp continuous_subtypeVal)).tendsto r).comp
        ht).isCompact_insert_range
    apply closedOn hd ((rowC.tendsto r).comp ht) hu _ hb
    · intro j y hy
      obtain ⟨i,hi,_⟩ := atom_index (u j) hy
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_insert_of_mem _ ⟨j,hi⟩⟩
    · intro j
      obtain ⟨a,_,he⟩ := hu j
      change cap n (packQ (u j)).val.val
      rw [← he];exact a.property
  exact isClosed_induced_iff.mpr ⟨D,c,Set.preimage_image_eq _ Subtype.val_injective⟩

theorem commonCompact {a : P E} {p : ℕ → P E}
    (h : ∀ U : Set E, IsOpen U → S a ⊆ U → ∀ᶠ j in atTop, S (p j) ⊆ U) :
    IsCompact (S a ∪ ⋃ j, S (p j)) := by
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hu hc
  obtain ⟨t,ht⟩ := (fin a).isCompact.elim_finite_subcover U hu (Set.subset_union_left.trans hc)
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (h _ (isOpen_biUnion fun _ _ => hu _) ht)
  have hv : IsCompact (⋃ j ∈ (↑(range m) : Set ℕ), S (p j)) :=
    (range m).finite_toSet.isCompact_biUnion fun j _ => (fin _).isCompact
  obtain ⟨v,hv'⟩ := hv.elim_finite_subcover U hu (by
    intro y hy
    obtain ⟨j,_,he⟩ := Set.mem_iUnion₂.mp hy
    exact hc (Or.inr (Set.mem_iUnion.mpr ⟨j,he⟩)))
  refine ⟨t ∪ v,?_⟩
  intro y hy
  have h' : y ∈ ⋃ i ∈ t, U i ∨ y ∈ ⋃ i ∈ v, U i := by
    rcases hy with ha|hb
    · exact Or.inl (ht ha)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
    rcases le_or_gt m j with q|q
    · exact Or.inl (hm j q hj)
    exact Or.inr (hv' (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr q,hj⟩))
  rcases h' with h1|h1
  · obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp h1
    exact Set.mem_iUnion₂.mpr ⟨i,mem_union_left _ hi,he⟩
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp h1
  exact Set.mem_iUnion₂.mpr ⟨i,mem_union_right _ hi,he⟩

end KW.R
end

/- Sizes -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] {n : ℕ}
def Down (K : Set (P E)) := ∀ a ∈ K, ∀ b : P E, S b ⊆ S a → b ∈ K
def LocalSizes (K : Set (P E)) :=
  ∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ n, ∀ b ∈ K, S b ⊆ U → cap n b.val
def BoundedHere (K : Set (P E)) :=
  ∀ a ∈ K, ∃ U : Set E, IsOpen U ∧ S a ⊆ U ∧ ∃ n, ∀ b ∈ K, S b ⊆ U → cap n b.val
theorem retainCap {a b : P E} (h : cap n a.val) (hs : S b ⊆ S a) : cap n b.val := by
  obtain ⟨v,hv⟩ := cover_of_cap h
  exact (count_iff _ _).mpr ⟨b.ok,v,fun _ hx => hv _ (hs hx)⟩

theorem localLift (K : Set (P E)) (hd : Down K) (hb : BoundedHere K)
    {s : I} (hs : 0 < s.val) :
    Continuous (fun a : ↥K => Q.mk (T s a.val)) := by
  apply continuous_iff_isClosed.mpr
  intro D hD
  apply IsSeqClosed.isClosed
  intro u a hu ht
  obtain ⟨U,ho,ha,n,hn⟩ := hb a.val a.property
  let p := fun j => T s (u j).val
  have hit (V : Set E) (hv : IsOpen V) (hv' : S a.val ⊆ V) : ∀ᶠ j in atTop, S (p j) ⊆ V :=
    ((tendsto_const_nhds (x:=s)).prodMk_nhds
      (continuous_subtypeVal.continuousAt.tendsto.comp ht)).eventually (localized hs hv hv')
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hit U ho ha)
  have h : Tendsto p atTop (𝓝 (T s a.val)) :=
    (TC.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (continuous_subtypeVal.continuousAt.tendsto.comp ht))
  exact closedOn (hD.preimage rowQ) (h.comp (tendsto_add_atTop_nat m))
    (fun j => hu _) (fun j => hn _ (hd _ (u (j+m)).property _ (Ssub _ _))
      (hm _ (Nat.le_add_left _ _))) (commonCompact hit)
    (fun j y hy => Or.inr (Set.mem_iUnion.mpr ⟨j+m,hy⟩))
def pureP (x : E) : P E := ⟨fun f => f x,by
  let r : Row E 1 := ⟨(fun _ => x,fun _ => 1),fun _ => zero_le_one,by simp⟩
  exact ⟨1,r,by funext f;simp [law,wt,pos,r]⟩⟩
theorem pureS (x : E) : S (pureP x) = {x} := by
  ext y
  change 0 < (if x ∈ ({y} : Set E) then (1:ℝ) else 0) ↔ y ∈ ({x} : Set E)
  by_cases h : x = y <;> simp [h,eq_comm]
theorem capCard (a : P E) (n : ℕ) : cap n a.val ↔ (fin a).toFinset.card ≤ n := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := cover_of_cap h
    have hsub : (fin a).toFinset ⊆ univ.image x := by
      intro y hy
      obtain ⟨i,hi⟩ := hx _ ((fin _).mem_toFinset.mp hy)
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥((fin a).toFinset)) (β:=Fin n)
      (by simpa using h)
    obtain ⟨x,_⟩ := nonempty a
    refine (count_iff _ _).mpr ⟨a.ok,Function.extend e Subtype.val (fun _ => x),?_⟩
    intro y hy
    let i : ↥((fin a).toFinset) := ⟨y,(fin _).mem_toFinset.mpr hy⟩
    exact ⟨e i,e.injective.extend_apply _ _ _⟩
theorem realize (s : Finset E) (h : s.Nonempty) : ∃ a : P E, S a = (s : Set E) := by
  letI : Nonempty (↥s) := ⟨⟨h.choose,h.choose_spec⟩⟩
  let p := fun i : ↥s => pureP i.val
  refine ⟨ave p,Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := aveS _ hy
    change y ∈ S (pureP i.val) at hi
    rw [pureS,Set.mem_singleton_iff] at hi
    exact hi.symm ▸ i.property
  · intro y hy
    let j : ↥s := ⟨y,hy⟩
    change 0 < ∑ i : ↥s, unitWeight (↥s) * (if i.val ∈ ({y} : Set E) then (1:ℝ) else 0)
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [j,uwpos]
    intro i _ hi
    have hne : i.val ≠ y := fun e => hi (Subtype.ext e)
    simp [hne]
theorem supportBound (K : Set (P E)) (hd : Down K) (hl : LocalSizes K) : BoundedHere K := by
  intro a _
  choose U ho hu N hn using hl
  let V := ⋃ x ∈ S a, U x
  let t := (fin a).toFinset
  refine ⟨V,isOpen_biUnion fun _ _ => ho _,fun x hx => Set.mem_iUnion₂.mpr ⟨x,hx,hu x⟩,
    ∑ x ∈ t, N x,?_⟩
  intro b hb hs
  let v := fun i => (fin b).toFinset.filter (· ∈ U i)
  have hsub : (fin b).toFinset ⊆ t.biUnion v := by
    intro y hy
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp (hs ((fin b).mem_toFinset.mp hy))
    exact mem_biUnion.mpr ⟨i,(fin a).mem_toFinset.mpr hi,mem_filter.mpr ⟨hy,hi'⟩⟩
  apply (capCard _ _).mpr
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => ?_))
  rcases (v i).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨c,hc⟩ := realize _ h
  have h0 : c ∈ K := hd _ hb _ (by rw [hc];exact fun y hy => (fin b).mem_toFinset.mp (mem_filter.mp hy).1)
  have h1 := (capCard c _).mp (hn i c h0 (by rw [hc];exact fun y hy => (mem_filter.mp hy).2))
  rwa [show (fin c).toFinset = v i from by ext y;simp [hc]] at h1

end KW.R
end

/- Separate -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
def small (e : ℝ) (h : 0 < e) : I :=
  ⟨min e 1,le_min h.le zero_le_one,min_le_right _ _⟩
theorem weakAll (p : X → P E) : Continuous p ↔
    ∀ f : E → ℝ, Continuous f → (∃ b : ℝ, ∀ y, |f y| ≤ b) →
      Continuous fun x => p x f := by
  constructor
  · rintro f0 f hf ⟨b,hb⟩
    let g := fun y => max (f y) 0
    let k := fun y => max (-f y) 0
    have h : (fun x => p x f) = fun x => p x g - p x k := by
      funext x
      rw [← sub]
      apply cong
      intro y _
      unfold g k
      rcases le_total (f y) 0 with hy|hy
      · rw [max_eq_right hy,max_eq_left (neg_nonneg.mpr hy)];ring
      · rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy)];ring
    rw [h]
    have ht : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h1 : Continuous (fun a : P E => a g) :=
      boundedL g (hf.max continuous_const) ht
        (fun y => ⟨le_max_right _ _,max_le (((le_abs_self _).trans (hb y)).trans
          (le_max_left _ _)) ht.le⟩)
    have h2 : Continuous (fun a : P E => a k) :=
      boundedL k (hf.neg.max continuous_const) ht
        (fun y => ⟨le_max_right _ _,max_le (((neg_le_abs _).trans (hb y)).trans
          (le_max_left _ _)) ht.le⟩)
    exact (h1.comp f0).sub (h2.comp f0)
  · exact fun h => continuous_iff_continuousAt.mpr fun _ => weakAt fun f hf hb =>
      (h f hf ⟨1,fun y => by rw [abs_of_nonneg (hb y).1];exact (hb y).2⟩).continuousAt
theorem separate (n : ℕ) (hn : 2 ≤ n) :
    Continuous (fun a : PL E n => Q.mk a.val) ↔ CompactSpace E := by
  refine ⟨fun c => ?_,fun h => boxed continuous_subtypeVal isCompact_univ n
    (fun a => a.property) (fun _ => Set.subset_univ _)⟩
  apply isCompact_univ_iff.mp
  rw [isCompact_iff_isSeqCompact]
  intro y _
  let x := y 0
  let t (j : ℕ) : I := small (rad j) (rad_pos j)
  let f (j : ℕ) := mix (pureP x) (pureP (y j)) (t j)
  have e (j) : cap n (f j).val := by
    let v (i : Fin n) := if i.val = 0 then x else y j
    refine (count_iff _ _).mpr ⟨(f j).ok,v,?_⟩
    intro z hz
    have h := mixS (pureP x) (pureP (y j)) (t j) hz
    rw [pureS,pureS] at h
    rcases h with h|h
    · exact ⟨⟨0,by omega⟩,by simpa [v] using (Set.mem_singleton_iff.mp h).symm⟩
    exact ⟨⟨1,by omega⟩,by simpa [v] using (Set.mem_singleton_iff.mp h).symm⟩
  have e0 : cap n (pureP x).val := by
    refine (count_iff _ _).mpr ⟨(pureP x).ok,fun _ => x,?_⟩
    intro z hz
    change z ∈ S (pureP x) at hz
    rw [pureS,Set.mem_singleton_iff] at hz
    exact ⟨⟨0,by omega⟩,hz.symm⟩
  let a (j) : PL E n := ⟨f j,e j⟩
  let b : PL E n := ⟨pureP x,e0⟩
  have tend : Tendsto a atTop (𝓝 b) := by
    apply tendsto_subtype_rng.mpr
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [rad_small hr] with j hj
    apply lt_of_le_of_lt _ hj
    rw [dist_comm]
    apply close' (rad_pos j)
    intro A B h
    change (if x ∈ A then (1:ℝ) else 0) ≤
      (1-(t j).val)*(if x ∈ B then (1:ℝ) else 0) +
      (t j).val * (if y j ∈ B then 1 else 0) + rad j
    have le : (t j).val ≤ rad j := min_le_left _ _
    have hb := (t j).property
    by_cases hx : x ∈ A
    · rw [ite_eq_left hx,ite_eq_left (h x hx x (by change dist x x < _;rw [dist_self];exact rad_pos j))]
      split <;> linarith [hb.1]
    rw [ite_eq_right hx]
    split <;> split <;> linarith [hb.1,hb.2]
  have hk := ((c.tendsto b).comp tend).isCompact_insert_range
  have hm (j : ℕ) : y j ∈ S (f j) := by
    change 0 < (1-(t j).val)*(if x ∈ ({y j} : Set E) then (1:ℝ) else 0) +
      (t j).val * (if y j ∈ ({y j} : Set E) then 1 else 0)
    rw [ite_eq_left (Set.mem_singleton _),mul_one]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (t j).property.2)
      (by split <;> simp)) (lt_min (rad_pos j) one_pos)
  obtain ⟨w,hw⟩ := poolSeq hk y (fun j => ⟨_,Set.mem_insert_of_mem _ (Set.mem_range_self j),hm j⟩)
  exact ⟨w,Set.mem_univ _,hw.tendsto_subseq⟩

end KW.R
end

/- Inverse -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X] {n : ℕ}
def limited (E : Type u) (n : ℕ) : Set (P E) := {a | cap n a.val}
theorem downStage (n : ℕ) : Down (limited E n) :=
  fun _ h _ hs => retainCap h hs
theorem boundedStage (n : ℕ) : BoundedHere (limited E n) :=
  fun _ _ => ⟨Set.univ,isOpen_univ,Set.subset_univ _,n,fun _ h _ => h⟩
def forgetQ (a : PQ E n) : PL E n := ⟨a.val.val,a.property⟩
theorem forgetC : Continuous (forgetQ (E:=E) (n:=n)) :=
  (QL.comp continuous_subtypeVal).subtype_mk _
def promote (s : I) (a : PL E n) : PQ E n :=
  ⟨⟨T s a.val⟩,retainCap a.property (Ssub _ _)⟩
theorem promoteC {s : I} (hs : 0 < s.val) : Continuous (promote (E:=E) (n:=n) s) :=
  (localLift _ (downStage n) (boundedStage n) hs).subtype_mk _
def Decreases (F : PL E n → PQ E n) := ∀ a, S (F a).val.val ⊆ S a.val
def totalVariation (a b : P E) :=
  sSup (Set.range fun A : Set E => |mass a.val A - mass b.val A|)
theorem tvAt (s : I) (a : P E) : totalVariation (T s a) a ≤ s.val/2 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨A,rfl⟩
  exact TV _ _ _
theorem stageSmall (n : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ F : PL E n → PQ E n, Continuous F ∧ Decreases F ∧
      (∀ f : E → E, (∀ x y, dist (f x) (f y) = dist x y) →
        ∀ a b : PL E n, b.val = send f a.val → (F b).val.val = send f (F a).val.val) ∧
      sSup (insert 0 (Set.range (fun a : PL E n => totalVariation (F a).val.val a.val))) < e := by
  let s := small e he
  have hs : 0 < s.val := lt_min he one_pos
  refine ⟨promote s,promoteC hs,fun _ => Ssub _ _,?_,?_⟩
  · intro f hf a b hb
    change T s b.val = send f (T s a.val)
    rw [hb,natural f hf]
  apply lt_of_le_of_lt _ (show s.val/2 < e from by
    have : s.val ≤ e := min_le_left _ _
    linarith)
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨a,rfl⟩)
  · exact half_pos hs |>.le
  exact tvAt s a.val
theorem prodTest {g : PQ E n × I → X}
    (hg : Continuous (fun p : Row E n × I => g (stageRow p.1,p.2))) : Continuous g := by
  have h (a : PQ E n) : Continuous fun y => g (a,y) := by
    obtain ⟨⟨⟨b,hb⟩⟩,r,hr⟩ := a
    change law r = b at hr
    subst b
    exact hg.comp ((continuous_const (y:=r)).prodMk continuous_id)
  let G : PQ E n → C(I,X) := fun a => ⟨_,h a⟩
  have hc : Continuous G := by
    apply continuous_iff_isClosed.mpr
    intro A ha
    apply (fixedQuotient _).mpr
    exact ha.preimage (ContinuousMap.curry (⟨_,hg⟩ : C(Row E n × I,X))).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨G,hc⟩
def segment (F : PL E n → PQ E n) (a : PL E n) (s : I) := mix a.val (F a).val.val s
theorem segS {F : PL E n → PQ E n} (hd : Decreases F) (a : PL E n) (s : I) :
    S (segment F a s) ⊆ S a.val :=
  (mixS _ _ _).trans (Set.union_subset (Set.Subset.refl _) (hd a))
def segL {F : PL E n → PQ E n} (hd : Decreases F) (z : PL E n × I) : PL E n :=
  ⟨segment F z.1 z.2,retainCap z.1.property (segS hd _ _)⟩
def segQ {F : PL E n → PQ E n} (hd : Decreases F) (z : PQ E n × I) : PQ E n :=
  ⟨⟨segment F (forgetQ z.1) z.2⟩,retainCap z.1.property (segS hd _ _)⟩
theorem arbitraryInverse {F : PL E n → PQ E n} (hc : Continuous F) (hd : Decreases F) :
    Continuous (forgetQ (E:=E) (n:=n)) ∧
    Continuous (segL hd) ∧ Continuous (segQ hd) ∧
    (∀ a, segL hd (a,ini) = a ∧ segL hd (a,last) = forgetQ (F a) ∧
      ∀ t, S (segL hd (a,t)).val ⊆ S a.val) ∧
    (∀ a, segQ hd (a,ini) = a ∧ segQ hd (a,last) = F (forgetQ a) ∧
      ∀ t, S (segQ hd (a,t)).val.val ⊆ S a.val.val) := by
  have c : Continuous fun u : PL E n × I => segment F u.1 u.2 :=
    mixC (continuous_subtypeVal.comp continuous_fst) (QL.comp
      (continuous_subtypeVal.comp (hc.comp continuous_fst))) continuous_snd
  refine ⟨forgetC,c.subtype_mk _,?_,fun a => ⟨Subtype.ext (mix0 _ _),Subtype.ext (mix1 _ _),
    segS hd a⟩,fun a => ⟨Subtype.ext (congrArg Q.mk (mix0 _ _)),
    Subtype.ext (congrArg Q.mk (mix1 _ _)),segS hd (forgetQ a)⟩⟩
  apply prodTest
  have h := c.comp (((forgetC.comp rowStage).comp (continuous_fst (Y:=I))).prodMk continuous_snd)
  refine (liftQ h (fun p => pos p.1) (fun i => (continuous_apply i).comp
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_fst))) ?_).subtype_mk _
  intro p y hy
  obtain ⟨i,hi,_⟩ := atom_index p.1 (segS hd _ _ hy)
  exact ⟨i,hi⟩

end KW.R
end

/- Restricted -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E]
abbrev Res (A : Model E) (K : Set (P E)) := {a : A.obj // A.read a ∈ K}
def mapRes (A B : Model E) (K : Set (P E)) (a : Res A K) : Res B K :=
  ⟨B.write (A.read a.val),by rw [B.rw];exact a.property⟩
def retractRes (A B : Model E) {K : Set (P E)} (hd : Down K) (b : Res B K) : Res A K :=
  ⟨A.write (T last (B.read b.val)),by rw [A.rw];exact hd _ b.property _ (Ssub _ _)⟩
def motion (A : Model E) {K : Set (P E)} (hd : Down K) (u : Res A K × I) : Res A K :=
  ⟨A.write (T u.2 (A.read u.1.val)),by rw [A.rw];exact hd _ u.1.property _ (Ssub _ _)⟩
theorem motionC (A : Model E) {K : Set (P E)} (hd : Down K) (ha : Follows A) :
    Continuous (motion A hd) :=
  (Continuous.comp ha ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
theorem motionS (A : Model E) {K : Set (P E)} (hd : Down K) (a : Res A K) (t : I) :
    S (A.read (motion A hd (a,t)).val) ⊆ S (A.read a.val) := by
  simp only [motion, A.rw];exact Ssub _ _
def Below (A B : Model E) := Continuous fun x : A.obj => B.write (A.read x)
theorem mapC (A B : Model E) (K : Set (P E)) (hc : Below A B) :
    Continuous (mapRes A B K) := (Continuous.comp hc continuous_subtypeVal).subtype_mk _
theorem resBackC (A B : Model E) {K : Set (P E)} (hd : Down K) (hb : BoundedHere K)
    (hq : Below (high E) A) : Continuous (retractRes A B hd) := by
  have c : Continuous fun b : Res B K => (⟨B.read b.val,b.property⟩ : ↥K) :=
    (B.down.comp continuous_subtypeVal).subtype_mk _
  exact (Continuous.comp hq ((localLift K hd hb (s:=last) one_pos).comp c)).subtype_mk _
theorem readMap (A B : Model E) (K : Set (P E)) (a : Res A K) :
    B.read (mapRes A B K a).val = A.read a.val := B.rw _
theorem readBack (A B : Model E) {K : Set (P E)} (hd : Down K) (b : Res B K) :
    S (A.read (retractRes A B hd b).val) ⊆ S (B.read b.val) := by
  simp only [retractRes,A.rw];exact Ssub _ _
theorem restrictEquiv (A B : Model E) {K : Set (P E)} (hd : Down K) (hb : BoundedHere K)
    (ha : Follows A) (hB : Follows B) (hq : Below (high E) A) (hc : Below A B) :
    Continuous (mapRes A B K) ∧ Continuous (retractRes A B hd) ∧
    Continuous (motion A hd) ∧ Continuous (motion B hd) ∧
    (∀ a, motion A hd (a,ini) = a ∧
      motion A hd (a,last) = retractRes A B hd (mapRes A B K a)) ∧
    (∀ b, motion B hd (b,ini) = b ∧
      motion B hd (b,last) = mapRes A B K (retractRes A B hd b)) := by
  refine ⟨mapC _ _ _ hc,resBackC _ _ hd hb hq,motionC _ _ ha,motionC _ _ hB,?_,?_⟩
  · intro a
    constructor
    · apply Subtype.ext
      simp only [motion,Tzero ini rfl,A.wr]
    · apply Subtype.ext
      simp only [motion,retractRes,mapRes,B.rw]
  intro b
  constructor
  · apply Subtype.ext
    simp only [motion,Tzero ini rfl,B.wr]
  · apply Subtype.ext
    simp only [motion,retractRes,mapRes,A.rw]

variable [TopologicalSpace X]
def over (f : E → X) (n : ℕ) : Set (P E) :=
  {a | cap n a.val ∧ ∃ x, S a ⊆ {y | f y = x}}
theorem overDown (f : E → X) (n : ℕ) : Down (over f n) := by
  rintro a ⟨ha,x,hx⟩ b hs
  exact ⟨retainCap ha hs,x,hs.trans hx⟩
theorem overBound (f : E → X) (n : ℕ) : BoundedHere (over f n) :=
  fun _ _ => ⟨Set.univ,isOpen_univ,Set.subset_univ _,n,fun _ h _ => h.1⟩
def base (A : Model E) (f : E → X) (n : ℕ) (a : Res A (over f n)) := a.property.2.choose
theorem onBase (A B : Model E) (f : E → X) (n : ℕ)
    (a : Res A (over f n)) (b : Res B (over f n))
    (h : S (B.read b.val) ⊆ S (A.read a.val)) : base B f n b = base A f n a := by
  obtain ⟨y,hy⟩ := nonempty (B.read b.val)
  exact (show f y = base B f n b from b.property.2.choose_spec hy).symm.trans
    (a.property.2.choose_spec (h hy))
theorem hitC {V : Set E} (h : IsOpen V) : IsOpen {a : P E | a.val ∈ hits V} := by
  rw [Metric.isOpen_iff]
  intro a ha
  obtain ⟨e,he,hh⟩ := hits_open h a.val a.ok ha
  exact ⟨e,he,fun b hb => hh b.val b.ok (close hb)⟩
theorem baseC (A : Model E) {f : E → X} (hf : Continuous f) (n : ℕ) :
    Continuous (base A f n) := by
  apply continuous_def.mpr
  intro U hu
  let p := fun a : Res A (over f n) => A.read a.val
  have he : base A f n ⁻¹' U = p ⁻¹' {a | a.val ∈ hits (f ⁻¹' U)} := by
    ext a
    constructor
    · intro h
      obtain ⟨y,hy⟩ := nonempty (p a)
      exact ⟨y,show f y ∈ U by rw [show f y = base A f n a from a.property.2.choose_spec hy];exact h,hy⟩
    rintro ⟨y,hy,hy'⟩
    change base A f n a ∈ U
    rw [← show f y = base A f n a from a.property.2.choose_spec hy']
    exact hy
  rw [he]
  exact (hitC (hu.preimage hf)).preimage (A.down.comp continuous_subtypeVal)

end KW.R
end

/- Fibres -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
def Admits (A : Model E) (f : E → X) (n : ℕ) :=
  ∃ s : X → Res A (over f n), Continuous s ∧ ∀ x, base A f n (s x) = x
def indexOf (A : Model E) (f : E → X) := least fun k => Admits A f (k+1)
theorem fiberInverse (A B : Model E) (f : E → X) (n : ℕ)
    (ha : Follows A) (hb : Follows B) (hq : Below (high E) A) (hc : Below A B) :
    Continuous (mapRes A B (over f n)) ∧ Continuous (retractRes A B (overDown f n)) ∧
    Continuous (motion A (overDown f n)) ∧ Continuous (motion B (overDown f n)) ∧
    (∀ a, motion A (overDown f n) (a,ini) = a ∧
      motion A (overDown f n) (a,last) = retractRes A B (overDown f n) (mapRes A B (over f n) a) ∧
      base B f n (mapRes A B (over f n) a) = base A f n a ∧
      ∀ t, base A f n (motion A (overDown f n) (a,t)) = base A f n a) ∧
    (∀ b, motion B (overDown f n) (b,ini) = b ∧
      motion B (overDown f n) (b,last) = mapRes A B (over f n) (retractRes A B (overDown f n) b) ∧
      base A f n (retractRes A B (overDown f n) b) = base B f n b ∧
      ∀ t, base B f n (motion B (overDown f n) (b,t)) = base B f n b) := by
  obtain ⟨c,d,e,g,j,k⟩ := restrictEquiv A B (overDown f n) (overBound f n) ha hb hq hc
  refine ⟨c,d,e,g,fun a => ⟨(j a).1,(j a).2,?_,fun t =>
    onBase _ _ _ _ _ _ (motionS A _ a t)⟩,fun b => ⟨(k b).1,(k b).2,
    onBase _ _ _ _ _ _ (readBack A B _ b),fun t => onBase _ _ _ _ _ _ (motionS B _ b t)⟩⟩
  apply onBase
  rw [readMap]
theorem admitsIff (A B : Model E) (f : E → X) (n : ℕ)
    (hq : Below (high E) A) (hc : Below A B) : Admits A f n ↔ Admits B f n := by
  constructor
  · rintro ⟨s,cs,hs⟩
    refine ⟨_,(mapC A B (over f n) hc).comp cs,fun x => Eq.trans ?_ (hs x)⟩
    apply onBase
    simp only [Function.comp_apply,readMap,Set.Subset.rfl]
  rintro ⟨s,cs,hs⟩
  exact ⟨_,(resBackC A B (overDown f n) (overBound f n) hq).comp cs,
    fun x => (onBase _ _ _ _ _ _ (readBack A B _ (s x))).trans (hs x)⟩
theorem allFibres {p : ℝ} (hp : 1 ≤ p) (o : E) (f : E → X) :
    (∀ n, (Admits (high E) f n ↔ Admits (water hp o) f n) ∧
      (Admits (water hp o) f n ↔ Admits (low E) f n)) ∧
    indexOf (high E) f = indexOf (water hp o) f ∧ indexOf (water hp o) f = indexOf (low E) f := by
  have c : Below (high E) (water hp o) := QW (Transport.costC (Transport.gaugePower hp) o)
  have one (n : ℕ) := admitsIff (high E) (water hp o) f n continuous_id c
  have two (n : ℕ) := admitsIff (water hp o) (low E) f n c WL
  exact ⟨fun n => ⟨one n,two n⟩,congrArg least (funext fun k => propext (one (k+1))),
    congrArg least (funext fun k => propext (two (k+1)))⟩

end KW.R
end

#print axioms KW.R.tailOpen
#print axioms KW.R.noEscape
#print axioms KW.R.compactBound
#print axioms KW.R.poolSeq
#print axioms KW.R.compactPool
#print axioms KW.R.drowC
#print axioms KW.R.present
#print axioms KW.R.boxCompact
#print axioms KW.R.criterion
#print axioms KW.R.boxed
#print axioms KW.R.promoteMap
#print axioms KW.R.rowQ
#print axioms KW.R.rowStage
#print axioms KW.R.compactData
#print axioms KW.R.closedOn
#print axioms KW.R.fixedQuotient
#print axioms KW.R.commonCompact
#print axioms KW.R.retainCap
#print axioms KW.R.localLift
#print axioms KW.R.pureS
#print axioms KW.R.capCard
#print axioms KW.R.realize
#print axioms KW.R.supportBound
#print axioms KW.R.weakAll
#print axioms KW.R.separate
#print axioms KW.R.downStage
#print axioms KW.R.boundedStage
#print axioms KW.R.forgetC
#print axioms KW.R.promoteC
#print axioms KW.R.tvAt
#print axioms KW.R.stageSmall
#print axioms KW.R.prodTest
#print axioms KW.R.segS
#print axioms KW.R.arbitraryInverse
#print axioms KW.R.motionC
#print axioms KW.R.motionS
#print axioms KW.R.mapC
#print axioms KW.R.resBackC
#print axioms KW.R.readMap
#print axioms KW.R.readBack
#print axioms KW.R.restrictEquiv
#print axioms KW.R.overDown
#print axioms KW.R.overBound
#print axioms KW.R.onBase
#print axioms KW.R.hitC
#print axioms KW.R.baseC
#print axioms KW.R.fiberInverse
#print axioms KW.R.admitsIff
#print axioms KW.R.allFibres
