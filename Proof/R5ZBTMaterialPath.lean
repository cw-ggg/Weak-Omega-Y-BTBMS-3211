import R5ZBTMaterialValid

/-! 在片和宿主间搬运查询与路径，证明抽出片的局部合法性。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {p q i j k r : ℕ} {a : Column} {z c o : ColAddr} {B E F : Forest} {W : List Key}

abbrev raisedQ (r : ℕ) (W : List Key) := W.map (kappa 0 r 1)

theorem Frame.ps (f : Frame E z p B) (ne : R5Z.Phys.raw B c ≠ []) :
    Scan.parents E (underCol z c) = (Scan.parents B c).map (· + z.num 0) := by
  unfold R5Z.Phys.raw at ne
  obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp (show (B.colAt c).isSome by cases t : B.colAt c <;> simp_all)
  rw [h,Option.getD_some] at ne
  rw [Scan.parents,Scan.parents,f.real h ne,h,Option.getD_some,Option.getD_some,raiseCol,
    treeMapCol_eq_map,List.map_map,List.map_map];rfl

theorem Frame.row_keys (f : Frame E z p B) (ne : R5Z.Phys.raw B c ≠ []) :
    keys (row E (underCol z c)) = raisedQ (z.num 0) (keys (row B c)) := by
  unfold R5Z.Phys.raw at ne
  obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp (show (B.colAt c).isSome by cases t : B.colAt c <;> simp_all)
  rw [h,Option.getD_some] at ne
  rw [row,row,num,R5Z.Phys.raw,R5Z.Phys.raw,f.real h ne,h,Option.getD_some,Option.getD_some]
  simp only [raisedQ,keys,priceRow,raiseCol,treeMapCol_eq_map,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  simpa only [one_mul,shift,push] using relKey_shift 0 (z.num 0) 1 (c.num 0) (by omega) e.2

theorem Frame.response (f : Frame E z p B) (ne : R5Z.Phys.raw B o ≠ []) :
    g (row E (underCol z o)) (raisedQ (z.num 0) W) = (g (row B o) W).map (· + z.num 0) := by
  rw [read_g,read_g,pos,f.row_keys ne,raisedQ,raisedQ,cursor_map (kappa_strictMono _ _ _),f.ps ne,
    List.getElem?_map];rfl

theorem Frame.up_path (f : Frame E z p B) (t : GPath B c W i j) :
    GPath E (underCol z c) (raisedQ (z.num 0) W) (i+z.num 0) (j+z.num 0) := by
  induction t with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨o,a,h⟩ := (read_edge _ _ _ _ _).mp e
    have ne : R5Z.Phys.raw B o ≠ [] := by
      intro n;rw [read_g,Scan.parents,← R5Z.Phys.raw,n,List.map_nil,List.getElem?_nil] at h;contradiction
    exact ih.tail ((read_edge _ _ _ _ _).mpr ⟨_,resolve z a,by rw [f.response ne,h];rfl⟩)

theorem Frame.down_path (f : Frame E z p B) (l : InL E) (m : c ∈ B.colAddrs)
    (t : GPath E (underCol z c) (raisedQ (z.num 0) W) (i+z.num 0) j) (h : z.num 0 ≤ j) :
    ∃ q, j = q+z.num 0 ∧ GPath B c W i q := by
  induction t with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ e ih =>
    have lt := edge_lt l.1 e
    obtain ⟨v,rfl,g⟩ := ih (h.trans lt.le)
    obtain ⟨u,a,b⟩ := (read_edge _ _ _ _ _).mp e
    have le := (ColAddr.resolve_lt a).trans_eq (num _ _)
    obtain ⟨o,r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 c v).mpr ⟨by omega,by omega⟩)
    obtain rfl := Option.some.inj (a.symm.trans (resolve z r))
    have ne : R5Z.Phys.raw B o ≠ [] := by
      intro n
      have o' := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp r).1
      obtain ⟨d,w⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp o')
      rw [R5Z.Phys.raw,w,Option.getD_some] at n;subst d
      rw [read_g,Scan.parents,f.col w] at b
      split at b
      · have z' := List.mem_of_getElem? b
        have u' := List.mem_singleton.mp (show _ ∈ [p] from z')
        exact f.1.not_ge (u' ▸ h)
      simp [raiseCol,treeMapCol_eq_map] at b
    rw [f.response ne] at b
    obtain ⟨q,b',rfl⟩ := Option.map_eq_some_iff.mp b
    exact ⟨_,rfl,g.tail ((read_edge _ _ _ _ _).mpr ⟨_,r,b'⟩)⟩

theorem Frame.target (f : Frame E z p B) (u : 0 < c.num 0) (n : k ≤ (parents B c).length) :
    cutStart E (underCol z c) k = cutStart B c k + z.num 0 ∧
    query E (underCol z c) k = raisedQ (z.num 0) (query B c k) := by
  cases k with
  | zero => exact ⟨by rw [cutStart,cutStart,if_pos rfl,if_pos rfl,num];omega,rfl⟩
  | succ k =>
    have ne : R5Z.Phys.raw B c ≠ [] := by
      intro h;rw [Scan.parents,← R5Z.Phys.raw,h] at n;simp at n
    constructor
    · rw [cutStart,cutStart,if_neg (by omega),if_neg (by omega),f.ps ne,List.getElem?_map,
        List.getElem?_eq_getElem (by omega : k+1-1 < (parents B c).length)];rfl
    rw [query,query,cutQuery,cutQuery,f.row_keys ne,raisedQ,raisedQ,← List.map_take,nu_map (kappa_strictMono _ _ _)]

theorem Frame.inL (f : Frame E z p B) (l : InL E) : InL B := by
  refine ⟨f.valid l,f.higher l,f.sorted l,?_,f.returns l⟩
  intro c m i q a
  have u := parent_lt (f.valid l) a
  have b := (List.getElem?_eq_some_iff.mp a).1
  have ne : R5Z.Phys.raw B c ≠ [] := by intro n;rw [parents,← R5Z.Phys.raw,n] at a;simp at a
  have r : (parents E (underCol z c))[i]? = some (q+z.num 0) := by
    rw [f.ps ne,List.getElem?_map,a];rfl
  obtain ⟨s,t⟩ := f.target (by omega : 0 < c.num 0) b.le
  have g := to_along (l.2.2.2.1 _ (f.mem m) i _ r) t
  rw [s] at g
  obtain ⟨v,e,j⟩ := f.down_path l m g (by omega)
  obtain rfl := Nat.add_right_cancel e
  exact of_along rfl j
end R5ZBTMaterial
