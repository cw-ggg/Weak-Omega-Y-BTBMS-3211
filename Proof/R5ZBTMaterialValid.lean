import R5ZBTMaterialFrame

/-! 将原表的父号、高度、次序和宿主返回条件传给抽出的片。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {p q i j k : ℕ} {a : Column} {z c o : ColAddr} {B E F : Forest}

theorem num (z c : ColAddr) : (underCol z c).num 0 = c.num 0 + z.num 0 :=
  (num_underCol _ _).trans (Nat.add_comm _ _)

theorem resolve (z : ColAddr) (h : c.resolve 0 i = some o) :
    (underCol z c).resolve 0 (i+z.num 0) = some (underCol z o) :=
  (ColAddr.resolve_spec _ _ _ _).mpr ⟨(onStack_underCol _ _ _).mpr
    (.inr ⟨o,((ColAddr.resolve_spec _ _ _ _).mp h).1,rfl⟩),by rw [num,ColAddr.resolve_num h]⟩

theorem mem_entry {e : EntryAddr} {x : ℕ × Forest} (h : E.entryAt e = some x) : e ∈ E.entryAddrs :=
  (Tree.mem_entryAddrs_iff _ _).mpr (by rw [h];rfl)

theorem Frame.valid (f : Frame E z p B) (l : InL E) : CondV B := by
  apply (condV_iff_lt _).mpr
  rintro ⟨c,i⟩ _ q F h
  have m := f.entry h
  have t := (condV_iff_lt _).mp l.1 _ (mem_entry m) _ _ m
  exact Nat.lt_of_add_lt_add_right (t.trans_eq (num _ _))

theorem Frame.higher (f : Frame E z p B) (l : InL E) : CondI B := by
  rintro ⟨c,i⟩ _ q F h _ a m
  have g := f.entry h
  have t : raiseCol (z.num 0) a ∈ (shift 0 (z.num 0) F).cols := by
    rw [shift,ker_map_cols];exact List.mem_map_of_mem m
  have n : shift 0 (z.num 0) F ≠ Tree.empty := by intro e;rw [e] at t;exact List.not_mem_nil t
  obtain ⟨u,H,w,e,y⟩ := l.2.1 _ (mem_entry g) _ _ g n _ t
  cases a with
  | nil => contradiction
  | cons e' a =>
    obtain ⟨j,J⟩ := e'
    have eq : j + z.num 0 = u := congrArg Prod.fst (List.cons.inj e).1
    refine ⟨j,J,a,rfl,?_⟩
    exact Nat.le_of_add_le_add_right (((num _ _).symm.le.trans y).trans_eq eq.symm)

theorem Frame.sorted (f : Frame E z p B) (l : InL E) : CondH B := by
  rintro c m i ⟨q,F⟩ ⟨r,G⟩ a b
  have get {i r : ℕ} {H : Forest} (e : ((B.colAt c).getD [])[i]? = some (r,H)) :
      ((E.colAt (underCol z c)).getD [])[i]? = some (r+z.num 0,shift 0 (z.num 0) H) := by
    obtain ⟨d,t⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
    rw [t,Option.getD_some] at e
    rw [f.real t (List.ne_nil_of_mem (List.mem_of_getElem? e)),Option.getD_some,
      raiseCol,treeMapCol_eq_map,List.getElem?_map,e];rfl
  rcases l.2.2.1 _ (f.mem m) _ _ _ (get a) (get b) with h|⟨e,h⟩
  · exact .inl (Nat.lt_of_add_lt_add_right h)
  exact .inr ⟨Nat.add_right_cancel e,le_of_not_gt (fun v => h.not_gt ((shift_lt_shift _ _).mpr v))⟩

theorem Frame.key (f : Frame E z p B) (h : B.entryAt ⟨c,i⟩ = some (q,F)) :
    relKey ((underCol z c).num 0) ((E.heightAt ⟨underCol z c,i⟩).getD Tree.empty) =
      kappa 0 (z.num 0) 1 (relKey (c.num 0) F) := by
  rw [Tree.heightAt,f.entry h,num]
  simpa only [one_mul,Option.map_some,Option.getD_some] using relKey_shift 0 (z.num 0) 1 (c.num 0) (by omega) F

theorem Frame.returns (f : Frame E z p B) (l : InL E) : CondS B := by
  rintro ⟨o,i⟩ m ⟨c,j⟩ _ ⟨t,q,G,e,r⟩
  obtain ⟨⟨a,F⟩,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_entryAddrs_iff _ _).mp m)
  have u : o.container c = some ⟨o,i⟩ := (ColAddr.container_spec _ _ _).mpr ⟨rfl,t⟩
  have v : (underCol z o).container (underCol z c) = some ⟨underCol z o,i⟩ := by
    rw [container_underCol,u];rfl
  have y := l.2.2.2.2 _ (mem_entry (f.entry g)) _ (mem_entry (f.entry e))
    ⟨((ColAddr.container_spec _ _ _).mp v).2,_,_,f.entry e,resolve z r⟩
  simp only [f.key e,f.key g] at y
  rw [Tree.heightAt,Tree.heightAt,e,g]
  exact (kappa_strictMono _ _ _).lt_iff_lt.mp y

theorem inside_ne (h : CondI B) (m : B.colAt c = some a) (ne : c.path ≠ []) : a ≠ [] := by
  obtain ⟨π,⟨i,j⟩,e⟩ := (List.eq_nil_or_concat c.path).resolve_left ne
  rw [List.concat_eq_append] at e
  have y : c = ⟨(⟨⟨π,i⟩,j⟩ : EntryAddr).heightPath,c.col⟩ := by rw [EntryAddr.heightPath,← e]
  rw [y] at m
  obtain ⟨_,_,_,t,_⟩ := condI_col_D7 h m
  rw [t];simp
end R5ZBTMaterial
