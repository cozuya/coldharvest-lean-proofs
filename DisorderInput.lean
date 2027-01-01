module
public import Mathlib
public import HiddenDisorder
@[expose] public section
noncomputable section

namespace DisorderInput

open Filter HiddenDisorder
open scoped Classical Topology

/-- Vertices reachable from the root in at most the specified number of edges. -/
def ball {U : Type} (E : U → U → Prop) (x : U) : ℕ → Set U
  | 0 => {x}
  | r + 1 => {v | v ∈ ball E x r ∨ ∃ u ∈ ball E x r, E u v}

/-- Adjacency in the disjoint union of A-indexed copies of G. -/
def copyAdj {V : Type} (G : SimpleGraph V) (A : Type) (x y : V × A) : Prop :=
  G.Adj x.1 y.1 ∧ x.2 = y.2

/-- Rooted induced balls are isomorphic via a bijection of the ambient vertex sets.
The ambient sets in this application always have equal finite cardinality. -/
def BallMatch {U W : Type} (E : U → U → Prop) (D : W → W → Prop)
    (r : ℕ) (x : U) (y : W) : Prop :=
  ∃ e : U ≃ W, e x = y ∧
    (∀ u, u ∈ ball E x r ↔ e u ∈ ball D y r) ∧
    ∀ u ∈ ball E x r, ∀ v ∈ ball E x r, E u v ↔ D (e u) (e v)

/-- Roots whose radius-r balls disagree under a proposed pairing of uniform roots.
The witnessing isomorphism of balls may be different at each root. -/
def badRoots {U W : Type} [Fintype U] (E : U → U → Prop) (D : W → W → Prop)
    (r : ℕ) (p : U ≃ W) : Finset U :=
  Finset.univ.filter fun x => ¬ BallMatch E D r x (p x)

/-- Common local limit in the Cauchy formulation for rooted-ball frequencies.
Replicate each graph by the order of the other to give equally many roots.
The minimum fraction of unmatched ball types is their total variation distance. -/
def CommonLocalLimit {V : ℕ → Type} [∀ n, Fintype (V n)]
    (G : ∀ n, Bool → SimpleGraph (V n)) : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε →
    ∃ M : ℕ, ∀ n ≥ M, ∀ m ≥ M,
      ∃ p : (V n × V m) ≃ (V m × V n),
        ((badRoots (copyAdj (G n false) (V m))
          (copyAdj (G m true) (V n)) r p).card : ℝ) ≤
          ε * (Fintype.card (V n × V m) : ℝ)

/-- Adjacency rank over the binary field, divided in the reals by the vertex count. -/
def normalizedAdjRank {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ((G.adjMatrix (ZMod 2)).rank : ℝ) / (Fintype.card V : ℝ)

open Finset
abbrev Bit := ZMod 2
abbrev Port := Fin 3 × Fin 3
abbrev Mark := Bool × (Port → Bool)
/-- A site records the graph part, labelling permutation, sheet and copied vertex. -/
abbrev Place (U : Type) := Bool × Equiv.Perm U × Bool × U

variable {U : Type} [Fintype U]

def neighbors (E : U → U → Prop) (x : U) := univ.filter (E x)

@[simp] lemma mem_neighbors {E : U → U → Prop} {x y : U} :
    y ∈ neighbors E x ↔ E x y := by simp [neighbors]

structure Net (U : Type) [Fintype U] where
  adj : U → U → Prop
  rev : ∀ {x y}, adj x y → adj y x
  deg : ∀ x, (neighbors adj x).card ≤ 3

omit [Fintype U] in
lemma number_exists (S : Finset U) :
    ∃ f : U → Fin 3, S.card ≤ 3 → Set.InjOn f ↑S := by
  by_cases h : S.card ≤ 3
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin 3) (by simpa)
    refine ⟨fun x => if h : x ∈ S then e ⟨x,h⟩ else 0, fun _ x hx y hy eq => ?_⟩
    simp only [dite_eq_left (show x ∈ S from hx), dite_eq_left (show y ∈ S from hy)] at eq
    exact congrArg Subtype.val (e.injective eq)
  exact ⟨fun _ => 0, fun a => (h a).elim⟩

def number (S : Finset U) := (number_exists S).choose

variable (A : Net U) (σ : Equiv.Perm U)

/-- Number the neighbours after labelling, so transporting labels preserves the numbers. -/
def portAt (x y : U) := number ((neighbors A.adj x).image σ) (σ y)

/-- Swapping the two ports on the other sheet gives the reverse edge the same name. -/
def edgeName (b : Bool) (x y : U) : Port :=
  if b then (portAt A σ y x, portAt A σ x y) else (portAt A σ x y, portAt A σ y x)

lemma name_inj (b : Bool) (x : U) : Set.InjOn (edgeName A σ b x) ↑(neighbors A.adj x) := by
  intro y hy z hz eq
  have h : portAt A σ x y = portAt A σ x z := by
    cases b <;> simp [edgeName] at eq
    · exact eq.1
    · exact eq.2
  exact σ.injective ((number_exists _).choose_spec (card_image_le.trans (A.deg x))
    (mem_image_of_mem σ hy) (mem_image_of_mem σ hz) h)

def Has (b : Bool) (x : U) (j : Port) := ∃ y, A.adj x y ∧ edgeName A σ b x y = j

def move (j : Port) (p : Bool × U) : Bool × U :=
  if h : Has A σ p.1 p.2 j then (!p.1, h.choose) else p

lemma move_edge {x y : U} (b : Bool) (h : A.adj x y) :
    move A σ (edgeName A σ b x y) (b,x) = (!b,y) := by
  have a : Has A σ b x (edgeName A σ b x y) := ⟨y,h,rfl⟩
  rw [move, dite_eq_left a]
  exact congrArg (Prod.mk (!b)) (name_inj A σ b x (mem_neighbors.mpr a.choose_spec.1)
    (mem_neighbors.mpr h) a.choose_spec.2)

lemma move_twice (j : Port) (p : Bool × U) : move A σ j (move A σ j p) = p := by
  obtain ⟨b,x⟩ := p
  by_cases h : Has A σ b x j
  · obtain ⟨y,hy,rfl⟩ := h
    rw [move_edge A σ b hy, show edgeName A σ b x y = edgeName A σ (!b) y x by
      cases b <;> rfl, move_edge A σ _ (A.rev hy), Bool.not_not]
  simp [move,h]

def mask (p : Bool × U) (j : Port) := decide (Has A σ p.1 p.2 j)

def row (c : Mark) : (Port → Unit → Bit) →ₗ[Bit] (Unit → Bit) where
  toFun z _ := ∑ j, if c.1 && c.2 j then z j () else 0
  map_add' x y := by
    funext u
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split <;> simp
  map_smul' a x := by
    funext u
    simp only [RingHom.id_apply, Pi.smul_apply, smul_sum]
    exact sum_congr rfl fun j _ => by split <;> simp

def shiftSite (D : Bool → Net U) (j : Port) (v : Place U) : Place U :=
  (v.1,v.2.1,move (D v.1) v.2.1 j v.2.2)

lemma shift_twice (D : Bool → Net U) (j : Port) : Function.Involutive (shiftSite D j) := by
  rintro ⟨i,σ,p⟩
  simp [shiftSite,move_twice]

section System
variable {W : ℕ → Type} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
  (D : ∀ n, Bool → Net (W n))

def system : PairData where
  Name := Port
  Colour := Mark
  InBit := Unit
  OutBit := Unit
  Port := Port
  Site n := Place (W n)
  finName := inferInstance
  finColour := inferInstance
  finIn := inferInstance
  finOut := inferInstance
  finPort := inferInstance
  finSite _ := inferInstance
  inhabitedSite _ := inferInstance
  step n j := ⟨shiftSite (D n) j,shiftSite (D n) j,shift_twice _ _,shift_twice _ _⟩
  colour n s v := (decide (v.1 = s), mask (D n v.1) v.2.1 v.2.2)
  portWord j := [(j,false)]
  row := row
end System

omit [Fintype U] in
lemma grow_ball {E : U → U → Prop} {x u : U} {d r : ℕ}
    (hu : u ∈ ball E x d) (h : d ≤ r) : u ∈ ball E x r := by
  induction h with
  | refl => exact hu
  | step _ ih => rw [ball]; exact Or.inl ih

omit [Fintype U] in
lemma next_ball {E : U → U → Prop} {x u v : U} {d : ℕ}
    (hu : u ∈ ball E x d) (h : E u v) : v ∈ ball E x (d+1) := by
  rw [ball]
  exact Or.inr ⟨u,hu,h⟩

structure LocalIso (A B : Net U) (r : ℕ) (x y : U) (e : Equiv.Perm U) : Prop where
  root : e x = y
  mem : ∀ u, u ∈ ball A.adj x r ↔ e u ∈ ball B.adj y r
  edges : ∀ u ∈ ball A.adj x r, ∀ v ∈ ball A.adj x r, A.adj u v ↔ B.adj (e u) (e v)

namespace LocalIso
variable {A B : Net U} {r d : ℕ} {x y u v : U} {e : Equiv.Perm U}
  (H : LocalIso A B r x y e)
include H

lemma maps (hu : u ∈ ball A.adj x d) (hd : d ≤ r) : e u ∈ ball B.adj y d := by
  induction d generalizing u with
  | zero => simp [ball] at hu; simp [hu,ball,H.root]
  | succ d ih =>
    have hv := grow_ball hu hd
    rw [ball] at hu ⊢
    rcases hu with a | ⟨v,hv',h⟩
    · exact Or.inl (ih a (by omega))
    exact Or.inr ⟨e v, ih hv' (by omega),
      (H.edges v (grow_ball hv' (by omega : d ≤ r)) u hv).mp h⟩

/-- Both endpoints must lie in the large balls. For the reverse implication, first
map the centre of this step into the smaller ball and then take one step there. -/
lemma incident (hu : u ∈ ball A.adj x d) (hd : d+1 ≤ r) (v : U) :
    A.adj u v ↔ B.adj (e u) (e v) := by
  have a := H.edges u (grow_ball hu (by omega : d ≤ r)) v
  constructor
  · intro h
    exact (a (grow_ball (next_ball hu h) hd)).mp h
  intro h
  exact (a ((H.mem v).mpr (grow_ball (next_ball (H.maps hu (by omega)) h) hd))).mpr h

lemma ports (hu : u ∈ ball A.adj x d) (hd : d+1 ≤ r) (v : U) :
    portAt A σ u v = portAt B (σ * e⁻¹) (e u) (e v) := by
  have eq : (neighbors A.adj u).image σ = (neighbors B.adj (e u)).image (σ * e⁻¹) := by
    ext z
    obtain ⟨w,rfl⟩ := σ.surjective z
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨t,ht,eq⟩
      exact ⟨e t, mem_neighbors.mpr ((H.incident hu hd t).mp (mem_neighbors.mp ht)),
        by simpa using eq⟩
    rintro ⟨t,ht,eq⟩
    obtain ⟨w',rfl⟩ := e.surjective t
    exact ⟨w',mem_neighbors.mpr ((H.incident hu hd w').mpr (mem_neighbors.mp ht)),
      by simpa using eq⟩
  simp [portAt,eq]

lemma names (hu : u ∈ ball A.adj x d) (hd : d+2 ≤ r) (b : Bool) (hv : A.adj u v) :
    edgeName A σ b u v = edgeName B (σ * e⁻¹) b (e u) (e v) := by
  rw [edgeName,edgeName,H.ports σ hu (by omega) v,H.ports σ (next_ball hu hv) hd u]

lemma exists_iff (hu : u ∈ ball A.adj x d) (hd : d+2 ≤ r) (b : Bool) (j : Port) :
    Has A σ b u j ↔ Has B (σ * e⁻¹) b (e u) j := by
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨e t,(H.incident hu (by omega) t).mp h,(H.names σ hu hd b h).symm⟩
  rintro ⟨t,h,rfl⟩
  obtain ⟨w,rfl⟩ := e.surjective t
  have hw := (H.incident hu (by omega) w).mpr h
  exact ⟨w,hw,H.names σ hu hd b hw⟩

lemma moves (hu : u ∈ ball A.adj x d) (hd : d+2 ≤ r) (b : Bool) (j : Port) :
    (move A σ j (b,u)).2 ∈ ball A.adj x (d+1) ∧
    move B (σ * e⁻¹) j (b,e u) = Prod.map id e (move A σ j (b,u)) := by
  by_cases h : Has A σ b u j
  · obtain ⟨v,hv,rfl⟩ := h
    rw [move_edge A σ b hv,H.names σ hu hd b hv,
      move_edge B _ b ((H.incident hu (by omega) v).mp hv)]
    exact ⟨next_ball hu hv,rfl⟩
  have h' := mt (H.exists_iff σ hu hd b j).mpr h
  simp [move,h,h',grow_ball hu (Nat.le_succ d)]

end LocalIso

abbrev Word := List (Port × Bool)

def travel (p : Bool × U) (w : Word) :=
  w.foldl (fun q a => move A σ a.1 q) p

/-- Two extra layers suffice to read both ports of every edge at an endpoint. -/
lemma travel_match {A B : Net U} {r d : ℕ} {x y : U} {e : Equiv.Perm U}
    (H : LocalIso A B r x y e) (w : Word) (p : Bool × U)
    (hu : p.2 ∈ ball A.adj x d) (hd : d + w.length + 2 ≤ r) :
    travel B (σ * e⁻¹) (Prod.map id e p) w = Prod.map id e (travel A σ p w) ∧
    mask A σ (travel A σ p w) = mask B (σ * e⁻¹) (travel B (σ * e⁻¹) (Prod.map id e p) w) := by
  induction w generalizing p d with
  | nil =>
    refine ⟨rfl,funext fun j => ?_⟩
    exact Bool.eq_iff_iff.mpr (by
      simp only [mask,decide_eq_true_eq]
      exact H.exists_iff σ hu hd p.1 j)
  | cons a w ih =>
    obtain ⟨b,u⟩ := p
    simp only [List.length_cons] at hd
    obtain ⟨hm,he⟩ := H.moves σ hu (by omega) b a.1
    simp only [travel,List.foldl_cons,Prod.map_apply,id_eq,he]
    exact ih _ hm (by omega)

section System
variable {W : ℕ → Type} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
  (D : ∀ n, Bool → Net (W n))

lemma walk_eq (n : ℕ) (i : Bool) (τ : Equiv.Perm (W n)) (p : Bool × W n) (w : Word) :
    walk (system D) n (i,τ,p) w = (i,τ,travel (D n i) τ p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    cases b <;> exact ih (move (D n i) τ j p)

lemma view_eq {n r k : ℕ} {x y : W n} {e : Equiv.Perm (W n)}
    (H : LocalIso (D n false) (D n true) r x y e) (τ : Equiv.Perm (W n))
    (b s : Bool) (w : Fin k → Word) (hw : ∀ a, (w a).length + 2 ≤ r) :
    viewAt (system D) n s w (false,τ,b,x) =
    viewAt (system D) n (!s) w (true,τ * e⁻¹,b,y) := by
  have m (a : Fin k) := travel_match τ H (w a) (b,x)
    (show x ∈ ball (D n false).adj x 0 by simp [ball]) (by simpa using hw a)
  have start : Prod.map id e (b,x) = (b,y) := by simp [H.root]
  simp only [start] at m
  refine Prod.ext (funext fun a => ?_) (funext fun a => funext fun c => ?_)
  · simp only [viewAt,walk_eq]
    exact Prod.ext (by cases s <;> rfl) (m a).2
  simp only [viewAt,walk_eq,(m a).1,(m c).1]
  apply Bool.eq_iff_iff.mpr
  simp [system,Place,Prod.ext_iff]
end System

def perRoot (f : Place U → ℝ) (i : Bool) (x : U) :=
  ∑ τ : Equiv.Perm U, ∑ b : Bool, f (i,τ,b,x)

/-- Group both graph parts by the paired vertex roots before comparing the two sides. -/
lemma sum_places (f : Place U → ℝ) (p : Equiv.Perm U) :
    ∑ z, f z = ∑ x, (perRoot f true (p x) + perRoot f false x) := by
  have part (i : Bool) :
      ∑ z : Equiv.Perm U × Bool × U, f (i,z) = ∑ x, perRoot f i x := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type_right,perRoot]
    rw [sum_comm]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,part,part,sum_add_distrib,Equiv.sum_comp p]

lemma root_bound (f : Place U → ℝ) (hf : ∀ z, |f z| ≤ 1) (i : Bool) (x : U) :
    |perRoot f i x| ≤ (Fintype.card (Equiv.Perm U) : ℝ) * 2 := by
  apply (abs_sum_le_sum_abs ..).trans
  rw [← nsmul_eq_mul, ← card_univ]
  apply sum_le_card_nsmul
  intro τ _
  rw [Fintype.sum_bool]
  apply (abs_add_le ..).trans
  linarith [hf (i,τ,true,x), hf (i,τ,false,x)]

/-- Each good root pairs the two parts by transporting all labellings. A bad root
costs at most two per site, with two sheets and two graph parts per labelling. -/
lemma mean_bound [Nonempty U] (f : Bool → Place U → ℝ) (hf : ∀ s z, |f s z| ≤ 1)
    (p : Equiv.Perm U) (bad : Finset U) (ε : ℝ)
    (hb : (bad.card : ℝ) ≤ ε / 2 * Fintype.card U)
    (good : ∀ x ∉ bad, ∃ e : Equiv.Perm U, ∀ τ b s,
      f s (false,τ,b,x) = f (!s) (true,τ * e⁻¹,b,p x)) :
    |(∑ z, f false z) / Fintype.card (Place U) -
     (∑ z, f true z) / Fintype.card (Place U)| ≤ ε := by
  let C : ℝ := Fintype.card (Equiv.Perm U)
  let diff := fun x => (perRoot (f false) true (p x) + perRoot (f false) false x) -
                       (perRoot (f true) true (p x) + perRoot (f true) false x)
  have point (x : U) : |diff x| ≤ if x ∈ bad then 8*C else 0 := by
    split
    · have a := fun s i u => abs_le.mp (root_bound _ (hf s) i u)
      unfold diff C
      apply abs_le.mpr
      constructor <;> linarith [a false true (p x),a false false x,a true true (p x),a true false x]
    next hx =>
      obtain ⟨e,h⟩ := good x hx
      have eq (s : Bool) : perRoot (f s) false x = perRoot (f (!s)) true (p x) := by
        unfold perRoot
        exact Fintype.sum_equiv (Equiv.mulRight e⁻¹) _ _ (fun τ => sum_congr rfl (fun b _ => h τ b s))
      simp [diff,eq,add_comm]
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < Fintype.card (Place U)),
    div_le_iff₀ (by positivity),sum_places (f false) p,sum_places (f true) p,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun x _ => point x)).trans
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hb (by unfold C; positivity : 0 ≤ 8*C)).trans
  simp only [Place,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,C]
  exact le_of_eq (by ring)

section Graph
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma copy_neighbors (v c : V) :
    neighbors (copyAdj G V) (v,c) = (G.neighborFinset v).image (fun w => (w,c)) := by
  ext ⟨w,d⟩
  simp [copyAdj,SimpleGraph.mem_neighborFinset,eq_comm]

def copies (hd : ∀ v, G.degree v ≤ 3) : Net (V × V) where
  adj := copyAdj G V
  rev h := ⟨h.1.symm,h.2.symm⟩
  deg := by
    rintro ⟨v,c⟩
    rw [copy_neighbors]
    exact card_image_le.trans (by rw [G.card_neighborFinset_eq_degree]; exact hd v)
end Graph

section Family
variable {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, Bool → SimpleGraph (V n))
    (hd : ∀ n i v, (G n i).degree v ≤ 3)

def nets (n : ℕ) (i : Bool) := copies (G n i) (hd n i)

lemma matched (hl : CommonLocalLimit G) : Matching (system (nets G hd)) := by
  intro k w ε he
  let r := univ.sup (fun a => (w a).length + 2)
  obtain ⟨M,hM⟩ := hl r (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop M] with n hn
  obtain ⟨p,hp⟩ := hM n hn n hn
  intro F hf
  let f := fun s (v : Place (V n × V n)) => F (viewAt (system (nets G hd)) n s w v)
  apply mean_bound f (fun _ _ => hf _) p _ ε hp
  intro x hx
  have h : BallMatch (copyAdj (G n false) (V n)) (copyAdj (G n true) (V n)) r x (p x) := by
    simpa [badRoots] using hx
  obtain ⟨e,hr,hm,ha⟩ := h
  refine ⟨e,fun τ b s => congrArg F ?_⟩
  exact view_eq (nets G hd) (n := n) (r := r) (e := e) (x := x) (y := p x)
    ⟨hr,hm,ha⟩ τ b s w (fun a => le_sup (f := fun a => (w a).length + 2) (mem_univ a))
end Family

/-- The valid names are exactly the injective image of the neighbour set. -/
lemma active_sum (b : Bool) (x : U) (f : Bool × U → Bit) :
    row (true,mask A σ (b,x)) (fun j _ => f (move A σ j (b,x))) () =
      ∑ y ∈ neighbors A.adj x, f (!b,y) := by
  have eq : univ.filter (fun j => Has A σ b x j) =
      (neighbors A.adj x).image (edgeName A σ b x) := by
    ext j
    rw [mem_filter,mem_image]
    simp [Has]
  change (∑ j, if true && mask A σ (b,x) j then f (move A σ j (b,x)) else 0) = _
  simp only [mask,Bool.true_and,decide_eq_true_eq]
  rw [← sum_filter,eq,sum_image (name_inj A σ b x)]
  exact sum_congr rfl fun y hy => congrArg f (move_edge A σ b (mem_neighbors.mp hy))

abbrev Index (V : Type) := Equiv.Perm (V × V) × Bool × V
abbrev ArrayBits (V : Type) := Place (V × V) → Unit → Bit

def readVec {V : Type} (z : ArrayBits V) (i : Bool) (t : Index V) (v : V) : Bit :=
  z (i,t.1,t.2.1,v,t.2.2) ()

section Rank
variable {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, Bool → SimpleGraph (V n))
    (hd : ∀ n i v, (G n i).degree v ≤ 3) (n : ℕ) (s : Bool)

abbrev op : ArrayBits (V n) →ₗ[Bit] ArrayBits (V n) := checks (system (nets G hd)) n s

lemma inactive (z : ArrayBits (V n)) (i : Bool) (hi : i ≠ s) (t : Index (V n)) (v : V n) :
    readVec (op G hd n s z) i t v = 0 := by
  change (∑ j : Port, if decide (i = s) && mask (nets G hd n i) t.1 (t.2.1,v,t.2.2) j
    then z (i,t.1,move (nets G hd n i) t.1 j (t.2.1,v,t.2.2)) () else 0) = 0
  simp [hi]

lemma active (z : ArrayBits (V n)) (t : Index (V n)) :
    readVec (op G hd n s z) s t =
      ((G n s).adjMatrix Bit).mulVecLin (readVec z s (t.1,!t.2.1,t.2.2)) := by
  obtain ⟨τ,b,c⟩ := t
  funext v
  let A := nets G hd n s
  change row (decide (s = s),mask A τ (b,v,c))
    (fun j _ => z (s,τ,move A τ j (b,v,c)) ()) () =
    ((G n s).adjMatrix Bit).mulVec (readVec z s (τ,!b,c)) v
  rw [decide_eq_true (Eq.refl s),active_sum A τ b (v,c) (fun p => z (s,τ,p) ()),
    SimpleGraph.adjMatrix_mulVec_apply]
  change (∑ u ∈ neighbors (copyAdj (G n s) (V n)) (v,c), z (s,τ,!b,u) ()) = _
  rw [copy_neighbors,sum_image]
  · rfl
  exact fun _ _ _ _ h => (Prod.mk.inj h).1

/-- Read the active output vectors, indexed by labelling, sheet and copy. -/
def restrictRange : LinearMap.range (op G hd n s) →ₗ[Bit]
    (Index (V n) → LinearMap.range ((G n s).adjMatrix Bit).mulVecLin) where
  toFun y t := ⟨readVec y.val s t, by
    obtain ⟨z,hz⟩ := y.property
    rw [← hz,active]
    exact LinearMap.mem_range_self _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inactive outputs vanish. For surjectivity, choose preimages independently
and put each on the opposite sheet. -/
lemma restrict_bijective : Function.Bijective (restrictRange G hd n s) := by
  constructor
  · intro y w h
    apply Subtype.ext
    funext ⟨i,τ,b,v,c⟩ ⟨⟩
    by_cases hi : i = s
    · subst i
      exact congrFun (congrArg Subtype.val (congrFun h (τ,b,c))) v
    obtain ⟨z,hz⟩ := y.property
    obtain ⟨u,hu⟩ := w.property
    rw [← hz,← hu]
    exact (inactive G hd n s z i hi (τ,b,c) v).trans
      (inactive G hd n s u i hi (τ,b,c) v).symm
  intro y
  choose z hz using fun t => (y t).property
  let u : ArrayBits (V n) := fun p _ =>
    z (p.2.1,!p.2.2.1,p.2.2.2.2) p.2.2.2.1
  refine ⟨⟨op G hd n s u,LinearMap.mem_range_self _ _⟩,?_⟩
  funext t
  apply Subtype.ext
  change readVec (op G hd n s u) s t = (y t).val
  rw [active]
  have eq : readVec u s (t.1,!t.2.1,t.2.2) = z t := by
    funext v
    simp [readVec,u]
  rw [eq]
  exact hz t

/-- Use the identity equivalence so the two finite enumerations need not coincide. -/
lemma site_eq : siteCount (system (nets G hd)) n = Fintype.card (Place (V n × V n)) := by
  unfold siteCount
  exact Fintype.card_congr (Equiv.refl (Place (V n × V n)))

open Module in
/-- Rank-nullity counts one copy of the adjacency rank for each active slice. -/
lemma dim_identity :
    Fintype.card (Index (V n)) * ((G n s).adjMatrix Bit).rank +
      nullity (system (nets G hd)) n s = siteCount (system (nets G hd)) n := by
  have h := (LinearEquiv.ofBijective _ (restrict_bijective G hd n s)).finrank_eq
  have hr := LinearMap.finrank_range_add_finrank_ker (op G hd n s)
  rw [h, Build.pi_dim] at hr
  have dim : finrank Bit (ArrayBits (V n)) = Fintype.card (Place (V n × V n)) := by
    unfold ArrayBits
    rw [Build.pi_dim,Module.finrank_pi,Fintype.card_unit,mul_one]
  rw [dim] at hr
  rw [site_eq]
  exact hr

lemma count_eq :
    siteCount (system (nets G hd)) n =
      2 * Fintype.card (Index (V n)) * Fintype.card (V n) := by
  rw [site_eq]
  simp only [Place,Index,Fintype.card_prod,Fintype.card_bool]
  ring

lemma gap_eq : rankGap (system (nets G hd)) n =
    (normalizedAdjRank (G n true) - normalizedAdjRank (G n false)) / 2 := by
  let X := system (nets G hd)
  let K : ℝ := Fintype.card (Index (V n))
  have h (i : Bool) :
      K * ((G n i).adjMatrix Bit).rank + (nullity X n i : ℝ) = siteCount X n := by
    unfold K X
    exact_mod_cast dim_identity G hd n i
  have diff : (nullity X n false : ℝ) - nullity X n true =
      K * (((G n true).adjMatrix Bit).rank - ((G n false).adjMatrix Bit).rank : ℝ) := by
    linarith [h true,h false]
  have count : (siteCount X n : ℝ) = 2 * K * Fintype.card (V n) := by
    unfold K X
    exact_mod_cast count_eq G hd n
  change rankGap X n = _
  rw [rankGap,diff,count,normalizedAdjRank,normalizedAdjRank]
  have hk : 0 < K := by unfold K; positivity
  have hn : (0 : ℝ) < Fintype.card (V n) := by positivity
  field_simp

end Rank

/-- Proposition prop:input. Equal-order subcubic graphs with a common local limit
and distinct limiting binary adjacency ranks give a one-bit matching parity system. -/
theorem input {V : ℕ → Type} [∀ n, Fintype (V n)]
    (G : ∀ n, Bool → SimpleGraph (V n)) (a₀ a₁ : ℝ)
    (hdeg : ∀ (n : ℕ) (i : Bool) (v : V n), (G n i).degree v ≤ 3)
    (hgrow : Tendsto (fun n => Fintype.card (V n)) atTop atTop)
    (hlocal : CommonLocalLimit G)
    (hrank₀ : Tendsto (fun n => normalizedAdjRank (G n false)) atTop (𝓝 a₀))
    (hrank₁ : Tendsto (fun n => normalizedAdjRank (G n true)) atTop (𝓝 a₁))
    (hlt : a₀ < a₁) :
    ∃ X : PairData, Fintype.card X.InBit = 1 ∧ Fintype.card X.OutBit = 1 ∧
      Tendsto (siteCount X) atTop atTop ∧ Matching X ∧
      Tendsto (rankGap X) atTop (𝓝 ((a₁ - a₀) / 2)) := by
  -- The limit formula holds for either ordering of the ranks.
  clear hlt
  obtain ⟨t,ht⟩ := eventually_atTop.1 (hgrow.eventually (eventually_ge_atTop 1))
  let W := fun n => V (n + t)
  let _ : ∀ n, Fintype (W n) := fun n => inferInstanceAs (Fintype (V (n+t)))
  let _ : ∀ n, Nonempty (W n) := fun n => Fintype.card_pos_iff.mp
    (ht (n+t) (Nat.le_add_left _ _))
  let H : ∀ n, Bool → SimpleGraph (W n) := fun n => G (n + t)
  have hd : ∀ n i v, (H n i).degree v ≤ 3 := fun n => hdeg (n+t)
  have hl : CommonLocalLimit H := by
    intro r ε he
    obtain ⟨M,hM⟩ := hlocal r ε he
    exact ⟨M,fun n hn m hm => hM (n+t) (hn.trans (Nat.le_add_right ..))
      (m+t) (hm.trans (Nat.le_add_right ..))⟩
  have tail := tendsto_add_atTop_nat t
  refine ⟨system (nets H hd), Fintype.card_unit, Fintype.card_unit, ?_, matched H hd hl, ?_⟩
  · apply tendsto_atTop_mono _ (hgrow.comp tail)
    intro n
    rw [count_eq]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [funext (gap_eq H hd)]
  exact ((hrank₁.comp tail).sub (hrank₀.comp tail)).div_const 2

end DisorderInput
