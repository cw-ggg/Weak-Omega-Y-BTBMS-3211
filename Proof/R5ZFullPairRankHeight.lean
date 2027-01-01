import R5ZFullPairRankLower
/-! 在维数一的物理表上，ω 系数至多为列号。满表的每个列顶都达到此界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFullPairRank.Height
open OmegaY Geometry Geometry.Frame Normalization Normalization.Low Normalization.Scale Expansion Dynamics
open OmegaY.PTO (Occurs Supported)
variable {F : Frame} {i j k q : ℕ} {u : F.Node}

theorem port {a : Row} {x : Fin F.width} (h : Port F a x)
    (low : ∀ v : F.Node, v.1 = x → Real v → (F.height v).coeff 1 ≤ x.val) :
    a.coeff 1 ≤ x.val+1 := by
  obtain ⟨⟨v,c,b,d,rfl⟩,_⟩ := h
  have e := low v c b.real
  rcases lt_trichotomy d 1 with t|rfl|t
  · rw [Row.coeff_bump_high t];omega
  · rw [Row.coeff_bump_at];omega
  rw [Row.coeff_bump_low t];omega

theorem height (f : F.Normal) (r : Real u) : (F.height u).coeff 1 ≤ u.1.val := by
  induction u using (InvImage.wf (fun v : F.Node => v.1.val) Nat.lt_wfRel.wf).induction with
  | h u ih =>
    rcases (one_le_height f.toOrdered r).eq_or_lt with e|l
    · rw [←e,show (1:Row).coeff 1 = 0 by decide];omega
    obtain ⟨_,p⟩ := father f (show Occurs F u.1 (F.height u) from ⟨u,rfl,r,rfl⟩) l
    obtain ⟨x,t⟩ := trace_of_path f (.one p)
    have lt : x.val < u.1.val := t.full.lt f.toOrdered
    exact (port t.port (fun v c z => (ih v (show v.1.val < u.1.val by rw [c];exact lt) z).trans (by rw [c]))).trans lt

theorem edge (f : F.Normal) (e : Bit F k q i j) : k ≤ q+1 := by
  obtain ⟨x,_,_,_,rfl,_,_,_,rfl,t⟩ := e
  exact port t.port (fun v c r => (height f r).trans (by rw [c]))

def Chain (F : Frame) := ∀ (x y : Fin F.width), y.val = x.val+1 → Marked F (Table.bare x.val 1) x.val y.val

theorem exact_top (f : F.Normal) (o : Disciplined F) (s : Supported F 1) (a : Chain F)
    (r : Real u) (l : F.upper u = none) : (F.height u).coeff 1 = u.1.val := by
  apply le_antisymm (height f r)
  induction u using (InvImage.wf (fun v : F.Node => v.1.val) Nat.lt_wfRel.wf).induction with
  | h u ih =>
    by_cases z : u.1.val = 0
    · omega
    let x : Fin F.width := ⟨u.1.val-1,by have := u.1.isLt;omega⟩
    have t : u.1.val = x.val+1 := by simp [x];omega
    obtain ⟨v,c,w,d⟩ := last_node f x
    have g := ih v (show v.1.val < u.1.val by rw [c];omega) w d
    rw [← c] at t
    obtain ⟨b,e,p⟩ := (marked_iff (i:=v.1) (j:=u.1)).mp (a _ _ t)
    have eq := e.eq f o (.inl (Tag.top w d 1))
    subst b
    obtain ⟨m,k,h,j⟩ := p.occurs f
    have b := column_le f k (fun _ q => by rw [l] at q;contradiction)
    have le := ((show Short (F.height m) from s m).stem (s u)).coeff_le b
    rw [j,Row.coeff_bump_at] at le;omega

theorem maximum (f : F.Normal) (o : Disciplined F) (s : Supported F 1) (a : Chain F)
    (l : i+1 < F.width) : Bit F (i+1) i i (i+1) := by
  let x : Fin F.width := ⟨i,by omega⟩
  let y : Fin F.width := ⟨i+1,l⟩
  obtain ⟨u,h,r,g⟩ := last_node f x
  have t : y.val = u.1.val+1 := by rw [h]
  obtain ⟨b,e,p⟩ := (marked_iff (i:=u.1) (j:=y)).mp (a _ _ t)
  have eq := e.eq f o (.inl (Tag.top r g 1))
  subst b
  obtain ⟨m,_,_,w⟩ := p.occurs f
  refine ⟨u.1,u.1,y,_,congrArg Fin.val h,congrArg Fin.val h,rfl,?_,?_,(Tag.top r g 1).port f,.inl rfl,p⟩
  · rw [←w];exact s m
  rw [Row.coeff_bump_at,exact_top f o s a r g,h]

open R5ZYLiftPosition (weak saturated sizes)

theorem actual (n : ℕ) :
    let A := OneY.Normalization.code (Bridge.read (weak (n+1)).val)
    A.n = n+2 ∧ A (n+1) n n (n+1) ∧ ∀ ⦃k q i j⦄, A k q i j → k ≤ q+1 := by
  let x := (weak (n+1)).val
  let F := Frame.ofMountain (diagram x)
  have f := diagram_normal x
  have s : KeyDimension x 1 := (Bridge.small_standard x (weak _).property).mpr
    (next_lex (s:=(PTO.root 2).val) (by decide) _)
  have w : F.width = n+2 := (Canonical.build_size (diagram_build x)).trans (sizes _).2
  have c : Chain F := by
    intro i j t
    have g := saturated 1 (n+1)
    exact (g (show j.val < n+2 by rw [←w];exact j.isLt)).mpr ⟨by omega,Loc.head _ _ _,le_rfl⟩
  change (OneY.Normalization.code (Bridge.read x)).n = n+2 ∧ _
  rw [←physical_code x s]
  exact ⟨w,maximum f (disciplined (diagram_build x)) s c (by change n+1 < F.width;omega),
    fun _ _ _ _ b => edge f b⟩
end R5ZFullPairRank.Height
