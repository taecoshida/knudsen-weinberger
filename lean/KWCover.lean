import KWWasserstein
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Homotopy.Basic

/- Mix -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


theorem listLaw (l : Law E) (s : Finset X) (d : X → E) (b : X → ℝ)
    (h : ∀ i, 0 ≤ b i) (hb : ∑ i ∈ s, b i = 1)
    (e : ∀ f, l f = ∑ i ∈ s, b i * f (d i)) : finiteLaw l := by
  let k := (Fintype.equivFin (↥s)).symm
  have eq (a : X → ℝ) : ∑ i, a (k i).val = ∑ x ∈ s, a x := by
    rw [← s.sum_attach]
    exact Fintype.sum_equiv k _ _ (fun i => rfl)
  refine ⟨_,⟨(fun i => d (k i).val,fun i => b (k i).val),fun _ => h _,(eq b).trans hb⟩,?_⟩
  exact funext fun f => (eq (fun i => b i * f (d i))).trans (e f).symm
theorem makeLaw (l : Law E) (s : Finset E) (h : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ l f)
    (hn : l (fun _ => 1) = 1) (e : ∀ f, l f = ∑ i ∈ s, atom l i * f i) : finiteLaw l := by
  refine listLaw l s id (atom l) (fun _ => h _ fun x => by split <;> simp) ?_ e
  simpa using (e (fun _ => 1)).symm.trans hn
def mix (a b : P E) (t : I) : P E where
  val f := (1 - t.val) * a f + t.val * b f
  ok := by
    let s := ((fin a).union (fin b)).toFinset
    refine makeLaw _ s (fun f h => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
      (posE a fun _ _ => h _)) (mul_nonneg t.property.1 (posE b fun _ _ => h _))) ?_ ?_
    · simp
    intro f
    change (1-t.val)*a f + t.val*b f = ∑ i ∈ s, ((1-t.val)*atom a.val i + t.val*atom b.val i)*f i
    rw [exp_sum a f s (by simp [s]),exp_sum b f s (by simp [s])]
    simp only [add_mul,mul_assoc,sum_add_distrib,mul_sum]
theorem mixS (a b : P E) (t : I) : S (mix a b t) ⊆ S a ∪ S b := by
  intro x hx
  change 0 < (1-t.val)*atom a.val x + t.val*atom b.val x at hx
  by_contra he
  apply not_lt.mpr _ hx
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2)
    (le_of_not_gt fun h => he (Or.inl h))) (mul_nonpos_of_nonneg_of_nonpos t.property.1
      (le_of_not_gt fun h => he (Or.inr h)))
abbrev ini := t0
abbrev last := t1
@[simp] theorem mix0 (a b : P E) : mix a b ini = a := by
  apply ext;intro f;simp [mix,ini,t0]
@[simp] theorem mix1 (a b : P E) : mix a b last = b := by
  apply ext;intro f;simp [mix,last,t1]
variable [MetricSpace E] [TopologicalSpace X]
theorem mixC {p q : X → P E} {s : X → I} (hp : Continuous p) (hq : Continuous q)
    (hs : Continuous s) : Continuous fun x => mix (p x) (q x) (s x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply weakAt
  intro f hf hb
  have c := continuous_subtypeVal.comp hs
  exact (((continuous_const.sub c).mul ((testL f hf hb).comp hp)).add
    (c.mul ((testL f hf hb).comp hq))).continuousAt
theorem Wmix {g : E → ℝ} {p q : X → W g} {t : X → I}
    (hp : Continuous p) (hq : Continuous q) (ht : Continuous t) :
    Continuous fun y => W.mk (g:=g) (mix (p y).val (q y).val (t y)) := by
  have c := continuous_subtypeVal.comp ht
  exact WC.mpr ⟨mixC (WL.comp hp) (WL.comp hq) ht,
    ((continuous_const.sub c).mul (momentC.comp hp)).add (c.mul (momentC.comp hq))⟩

end KW.R
end

/- Vertex -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X] [TopologicalSpace Y]
def enumerate (s : Finset E) (i : Fin (Fintype.card (↥s))) : E := ((Fintype.equivFin (↥s)).symm i).val
theorem enumRange (s : Finset E) : Set.range (enumerate s) = (s : Set E) := by
  ext x
  refine ⟨?_,fun h => ⟨(Fintype.equivFin (↥s)) ⟨x,h⟩,by simp [enumerate]⟩⟩
  rintro ⟨i,rfl⟩
  exact ((Fintype.equivFin (↥s)).symm i).property
theorem representing {n : ℕ} (a : P E) (v : Fin n → E) (t : S a ⊆ Set.range v) :
      ∃ w : Weights n, row (display v w) = a := by
    obtain ⟨_,m,r,rfl⟩ := a
    obtain ⟨i0,h0⟩ := nonempty (row r)
    obtain ⟨k0,_⟩ := t h0
    have hk : ∀ i, ∃ k, wt r i ≠ 0 → v k = pos r i := by
      intro i
      by_cases hi : wt r i = 0
      · exact ⟨k0,fun he => (he hi).elim⟩
      obtain ⟨k,hk⟩ := t (show pos r i ∈ S (row r) from
        (lt_of_le_of_ne (nn r i) (Ne.symm hi)).trans_le (wt_le_atom r i))
      exact ⟨k,fun _ => hk⟩
    choose c hcc using hk
    let w := fun k => ∑ i, if c i = k then wt r i else 0
    have hw : valid w := by
      constructor
      · exact fun k => sum_nonneg fun i _ => by split <;> simp [nn]
      · unfold w;rw [sum_comm];simpa using norm r
    let d : Row E n := ⟨(v,w),hw⟩
    refine ⟨⟨fun i => ⟨w i,hw.1 i,one d i⟩,hw.2⟩,ext ?_⟩
    intro g
    change ∑ k, w k * g (v k) = ∑ i, wt r i * g (pos r i)
    simp only [w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : wt r i = 0
    · simp [hi]
    · simp [hcc i hi]

abbrev Face (s : Finset E) := {a : P E // S a ⊆ (s : Set E)}
instance (s : Finset E) : CompactSpace (Face s) := by
  let x := enumerate s
  let d := fun w => row (display x w)
  have c : Continuous d := rowC.comp
    ((continuous_const.prodMk (continuous_pi fun i => continuous_subtypeVal.comp
      ((continuous_apply i).comp continuous_subtypeVal))).subtype_mk _)
  have eq : {a : P E | S a ⊆ (s : Set E)} = Set.range d := by
    ext a
    constructor
    · intro h
      exact representing a x (by rw [show Set.range x = _ from enumRange s];exact h)
    rintro ⟨w,rfl⟩
    intro y hy
    obtain ⟨i,hi,_⟩ := atom_index (display x w) hy
    exact (show Set.range x ⊆ (s : Set E) from (enumRange s).le) ⟨i,hi⟩
  refine (isCompact_iff_compactSpace (s:={a : P E | S a ⊆ (s : Set E)})).mp ?_
  rw [eq];exact isCompact_range c
structure V (E : Type u) where
  val : P E
def packV {s : Finset E} (a : Face s) : V E := ⟨a.val⟩
instance : TopologicalSpace (V E) where
  IsOpen U := ∀ s, IsOpen ((packV (s:=s)) ⁻¹' U)
  isOpen_univ := fun _ => isOpen_univ
  isOpen_inter _ _ ha hb n := (ha n).inter (hb n)
  isOpen_sUnion s hs n := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht n
theorem VC {f : V E → X} :
    Continuous f ↔ ∀ s, Continuous (fun a : Face s => f (packV a)) :=
  ⟨fun h n => h.comp (Continuous.mk fun _ hU => hU n),
    fun h => Continuous.mk fun _ hU n => hU.preimage (h n)⟩
theorem Vprod [LocallyCompactSpace Y] {g : V E × Y → X}
    (hg : ∀ s, Continuous (fun p : Face s × Y => g (packV p.1,p.2))) :
    Continuous g := by
  have h (a : V E) : Continuous fun y => g (a,y) := by
    let v : Face (fin a.val).toFinset := ⟨a.val,by simp⟩
    exact (hg _).comp ((continuous_const (y:=v)).prodMk continuous_id)
  let G : V E → C(Y,X) := fun a => ⟨_,h a⟩
  have hc : Continuous G := by
    apply VC.mpr
    intro s
    exact (ContinuousMap.curry (⟨_,hg s⟩ : C(Face s × Y,X))).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨G,hc⟩
def LF (p : X → P E) := ∀ x, ∃ s : Finset E, ∀ᶠ y in 𝓝 x, S (p y) ⊆ (s : Set E)
theorem liftV {p : X → P E} (hp : Continuous p) (h : LF p) :
    Continuous (fun x => V.mk (p x)) := by
  apply Continuous.mk
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨s,hs⟩ := h x
  obtain ⟨B,hB,hB'⟩ := (hu s : IsOpen ((packV (s:=s)) ⁻¹' U))
  have hb : p x ∈ B := by
    change (⟨p x,hs.self_of_nhds⟩ : Face s) ∈ Subtype.val ⁻¹' B
    rw [hB'];exact hx
  filter_upwards [hs,(hB.preimage hp).mem_nhds hb] with y hy h
  change (⟨p y,hy⟩ : Face s) ∈ packV ⁻¹' U
  rw [←hB'];exact h
theorem VL : Continuous (V.val (E:=E)) := VC.mpr fun _ => continuous_subtypeVal
theorem VQ : Continuous fun a : V E => Q.mk a.val := by
  apply VC.mpr
  intro s
  exact liftQ continuous_subtypeVal (fun _ => enumerate s)
    (fun _ => continuous_const) (fun a => by rw [enumRange];exact a.property)

end KW.R
end

/- Model -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
theorem QmixFace (s : Finset E) :
    Continuous (fun u : Q E × (Face s × I) => Q.mk (mix u.1.val u.2.1.val u.2.2)) := by
  apply Qprod
  intro n
  let e := Fintype.equivFin (Fin n ⊕ (↥s))
  let x := fun (r : Row E n) (i : Fin _) => Sum.elim (pos r) Subtype.val (e.symm i)
  apply liftQ (mixC (rowC.comp continuous_fst)
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)) (fun u => x u.1)
  · intro i
    unfold x
    cases e.symm i with
    | inl j => exact (continuous_apply j).comp (continuous_fst.comp
        (continuous_subtypeVal.comp continuous_fst))
    | inr j => exact continuous_const
  intro u y hy
  rcases mixS _ _ _ hy with h|h
  · obtain ⟨i,hi,_⟩ := atom_index u.1 h
    exact ⟨e (.inl i),by simp [x,hi]⟩
  · exact ⟨e (.inr ⟨y,u.2.1.property h⟩),by simp [x]⟩
theorem VmixFace (s : Finset E) :
    Continuous (fun u : V E × (Face s × I) => V.mk (mix u.1.val u.2.1.val u.2.2)) := by
  apply Vprod
  intro r
  apply liftV (mixC (continuous_subtypeVal.comp continuous_fst)
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd))
  intro u
  refine ⟨r ∪ s,Eventually.of_forall fun v => ?_⟩
  rw [Finset.coe_union]
  exact (mixS _ _ _).trans (Set.union_subset_union v.1.property v.2.1.property)
theorem TVert : Continuous fun u : V E × I => V.mk (T u.2 u.1.val) := by
  apply Vprod
  intro s
  refine liftV (p:=fun u : Face s × I => T u.2 u.1.val)
    (TC.comp (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))) ?_
  exact fun _ => ⟨s,Eventually.of_forall fun u => (Ssub _ _).trans u.1.property⟩
structure Model (E : Type u) [MetricSpace E] where
  obj : Type u
  top : TopologicalSpace obj
  read : obj → P E
  write : P E → obj
  rw : ∀ x, read (write x) = x
  wr : ∀ x, write (read x) = x
  down : @Continuous obj (P E) top _ read
  up : @Continuous (V E) obj _ top (fun a => write a.val)
attribute [instance] Model.top
abbrev low (E : Type u) [MetricSpace E] : Model E :=
  ⟨P E,inferInstance,id,id,fun _ => rfl,fun _ => rfl,continuous_id,VL⟩
abbrev high (E : Type u) [MetricSpace E] : Model E :=
  ⟨Q E,inferInstance,Q.val,Q.mk,fun _ => rfl,fun _ => rfl,QL,VQ⟩
abbrev weakV (E : Type u) [MetricSpace E] : Model E :=
  ⟨V E,inferInstance,V.val,V.mk,fun _ => rfl,fun _ => rfl,VL,continuous_id⟩
abbrev mid (g : E → ℝ) (hg : Continuous g) : Model E :=
  ⟨W g,inferInstance,W.val,W.mk,fun _ => rfl,fun _ => rfl,WL,(QW hg).comp VQ⟩
def Follows (A : Model E) :=
  Continuous (fun p : A.obj × I => A.write (T p.2 (A.read p.1)))
def Blends (A : Model E) :=
  ∀ s : Finset E, Continuous (fun u : A.obj × (Face s × I) =>
    A.write (mix (A.read u.1) u.2.1.val u.2.2))
def Good (A : Model E) := Follows A ∧ Blends A
theorem goodV : Good (weakV E) := ⟨TVert,VmixFace⟩
theorem goodQ : Good (high E) := ⟨TQ,QmixFace⟩
theorem goodL : Good (low E) := ⟨TC.comp continuous_swap,fun s =>
  mixC continuous_fst (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)⟩
theorem goodW (g : E → ℝ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    Good (mid g hg) := by
  refine ⟨(TW hg hn).comp continuous_swap,fun s => ?_⟩
  have c : Continuous (fun a : Face s => W.mk (g:=g) a.val) :=
    (QW hg).comp (VQ.comp (Continuous.mk fun _ h => h s))
  exact Wmix continuous_fst (c.comp (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd)
theorem blendLF (A : Model E) (ha : Blends A) {p : X → A.obj} {q : X → P E} {s : X → I}
    (hp : Continuous p) (hq : Continuous q) (hf : LF q) (hs : Continuous s) :
    Continuous (fun x => A.write (mix (A.read (p x)) (q x) (s x))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨t,h⟩ := hf x
  let D := {y | S (q y) ⊆ (t : Set E)}
  apply ContinuousWithinAt.continuousAt (s:=D) _ h
  rw [continuousWithinAt_iff_continuousAt_domRestrict (h:=mem_of_mem_nhds h)]
  have c : Continuous (fun a : ↥D => (⟨q a.val,a.property⟩ : Face t)) :=
    (hq.comp continuous_subtypeVal).subtype_mk _
  exact ((ha t).comp ((hp.comp continuous_subtypeVal).prodMk
    (c.prodMk (hs.comp continuous_subtypeVal)))).continuousAt

end KW.R
end

/- Blend -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] [TopologicalSpace X]
abbrev Unity (X : Type v) [TopologicalSpace X] (Y : Type w) :=
  PartitionOfUnity Y X Set.univ
def takeP (q : Unity X Y) (d : Y → E) (x : X) : P E where
  val f := ∑ i ∈ q.fintsupport x, q i x * f (d i)
  ok := by
    have eq : ∑ i ∈ q.fintsupport x, q i x = 1 := by
      rw [← finsum_eq_sum_of_support_subset]
      · exact q.sum_eq_one (Set.mem_univ x)
      exact fun i hi => (q.mem_fintsupport_iff x i).mpr (subset_closure hi)
    exact listLaw _ _ d _ (fun i => q.nonneg i x) eq (fun _ => rfl)
theorem takeS (q : Unity X Y) (d : Y → E) (x : X) :
    S (takeP q d x) ⊆ (↑((q.fintsupport x).image d) : Set E) := by
  intro y hy
  by_contra t
  change 0 < ∑ i ∈ q.fintsupport x, q i x * (if d i ∈ ({y} : Set E) then 1 else 0) at hy
  have he (i) (hi : i ∈ q.fintsupport x) : d i ≠ y := fun e => t (mem_image.mpr ⟨i,hi,e⟩)
  rw [sum_eq_zero (fun i hi => by simp [he i hi])] at hy
  exact lt_irrefl _ hy
theorem takeLF (q : Unity X Y) (d : Y → E) : LF (takeP q d) := by
  intro x
  refine ⟨(q.fintsupport x).image d,?_⟩
  filter_upwards [q.eventually_fintsupport_subset x] with y hy
  exact fun i h => image_subset_image hy (takeS q d y h)
theorem takeC (q : Unity X Y) (d : Y → E) : Continuous (takeP q d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply weakAt
  intro f _ _
  have c : Continuous (fun y => ∑ i ∈ q.fintsupport x, q i y * f (d i)) :=
    continuous_finsetSum _ fun i _ => (q i).continuous.mul continuous_const
  apply c.continuousAt.congr
  filter_upwards [q.eventually_fintsupport_subset x] with y hy
  symm
  apply sum_subset hy
  intro i _ hi
  rw [show q i y = 0 from Classical.byContradiction fun h => hi ((q.mem_fintsupport_iff y _).mpr
    (subset_closure h)),zero_mul]

variable {G : Type w} [Fintype G] [Nonempty G]
def unitWeight (G : Type*) [Fintype G] : ℝ := (Fintype.card G : ℝ)⁻¹
theorem uwpos (G : Type*) [Fintype G] [Nonempty G] : 0 < unitWeight G :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
theorem uwsum (G : Type*) [Fintype G] [Nonempty G] :
    ∑ _ : G, unitWeight G = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul,unitWeight,mul_inv_cancel₀]
  exact (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card G:ℝ)).ne'
def ave (p : G → P E) : P E where
  val f := ∑ i, unitWeight G * p i f
  ok := by
    let s := univ.biUnion (fun i => (fin (p i)).toFinset)
    have hs (i : G) : S (p i) ⊆ (s : Set E) :=
      fun x hx => mem_biUnion.mpr ⟨i,mem_univ _,(fin _).mem_toFinset.mpr hx⟩
    refine makeLaw _ s (fun f h => sum_nonneg fun i _ =>
      mul_nonneg (uwpos G).le (posE _ fun _ _ => h _)) ?_ ?_
    · simpa using uwsum G
    intro f
    change ∑ i, unitWeight G * p i f =
      ∑ x ∈ s, (∑ i, unitWeight G * atom (p i).val x) * f x
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [exp_sum _ f s (hs i),mul_sum]
    simp only [mul_assoc]
theorem aveS (p : G → P E) {x} (h : x ∈ S (ave p)) : ∃ i, x ∈ S (p i) := by
  by_contra! bad
  exact not_lt.mpr (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (uwpos G).le (le_of_not_gt (bad i))) h
theorem aveC {p : G → X → P E} (h : ∀ i, Continuous (p i)) :
    Continuous (fun x => ave (fun i => p i x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply weakAt
  intro f hf hb
  exact (continuous_finsetSum univ fun i _ =>
    continuous_const.mul ((testL f hf hb).comp (h i))).continuousAt
theorem aveLF {p : G → X → P E} (h : ∀ i, LF (p i)) :
    LF (fun x => ave (fun i => p i x)) := by
  intro x
  choose s hs using fun i => h i x
  refine ⟨univ.biUnion s,?_⟩
  filter_upwards [eventually_all.mpr hs] with y hy
  intro z hz
  obtain ⟨i,hi⟩ := aveS _ hz
  exact mem_biUnion.mpr ⟨i,mem_univ _,hy i hi⟩

abbrev water {p : ℝ} (hp : 1 ≤ p) (o : E) :=
  mid (Transport.cost (Transport.power p) o) (Transport.costC (Transport.gaugePower hp) o)
end KW.R
end
/- Realization -/
noncomputable section
open scoped Classical
open Topology Filter Finset
namespace KW.R
universe u v w
variable {E : Type u} {X : Type v} {Y : Type w}


variable [MetricSpace E] {s : Finset E}
theorem coordC (s : Finset E) (i : E) :
    Continuous (fun a : Face s => atom a.val.val i) := by
  have hx : ((↑(s.erase i) : Set E)ᶜ) ∈ 𝓝 i :=
    (s.erase i).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hx
  obtain ⟨f,hf,hb,ht,hu⟩ := bump {i} hd
  have eq : (fun a : Face s => atom a.val.val i) = fun a : Face s => a.val f := by
    funext a
    apply cong
    intro x hx'
    change (if x ∈ ({i} : Set E) then (1:ℝ) else 0) = f x
    by_cases hi : x = i
    · subst x;simpa using (ht i (mem_singleton_self i)).symm
    rw [ite_eq_right (show x ∉ ({i} : Set E) from hi)]
    apply le_antisymm (hb x).1
    apply le_of_not_gt
    intro t
    obtain ⟨y,hy,hc⟩ := hu x t
    rw [mem_singleton] at hy
    subst y
    exact h (Metric.mem_ball'.mpr hc) (mem_erase.mpr ⟨hi,a.property hx'⟩)
  rw [eq]
  exact (testL f hf hb).comp continuous_subtypeVal
end KW.R
end
