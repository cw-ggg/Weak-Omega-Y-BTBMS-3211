import R5ZGraftBTPay

/-! 末弱区挂接与 §3.2 的字母充要条件。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}
theorem weak_test (s : Strong x.val.val) (st : Stripe x.val.val 2) (t : 2 < width x.val.val) (l : y.val.val < x.val.val)
    (hist : History x.val.val es) (ok : InL (appendV x.val.val y.val.val))
    (up : IsUpward (appendV x.val.val y.val.val) (spot x.val.val a) k q)
    (path : Along (appendV x.val.val y.val.val) (spot x.val.val a) k q)
    (res : (spot x.val.val a).resolve 0 q = some o) :
    test (appendV x.val.val y.val.val) (spot x.val.val a) o k q := by
  rcases lt_or_ge q (width x.val.val) with low|high
  · have m := (weak_mem _ _ _).mp (isUpward_iff_parents_D7.mp up).1
    obtain ⟨c,u⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
    have z := empty_low t ok low up path
    rw [R5Z.Phys.raw,u,Option.getD_some] at z;subst c
    have f := of_not_not (fun h => inside_ne (std_inL y.val.property).2.1 u h rfl)
    have b := paint_col x.val.val y.val.val a
    rw [u,Option.map_some,if_pos f,paint_nil] at b
    obtain ⟨π,i⟩ := a;change π = [] at f;subst π
    obtain rfl := Option.some.inj (res.symm.trans (outer_path.mpr (low.trans_le (Nat.le_add_right _ i))))
    have e := head_empty ((strong_raw _).mp s).1;rw [List.head?_eq_getElem?] at e
    exact bare_test e s st t l hist ok low (i:=i) b up path
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
  have k := ColAddr.resolve_lt res;rw [spot,num_underCol,outer_num] at k
  unfold R5ZTreeBT.width at k
  obtain ⟨o',r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a j).mpr ⟨by omega,by omega⟩)
  obtain rfl := Option.some.inj (res.symm.trans (spot_resolve _ r))
  rw [Nat.add_comm (width x.val.val)] at up path ⊢
  exact inside t ok y.val.property up path r

theorem weak_step (u : DoubleBlock d) (g : Admission (anchor n) x d) (hist : History x.val.val es)
    (l : y.val.val < x.val.val) : Native (appendV x.val.val y.val.val) := by
  have t := tall u g
  have s := g.2.1.1
  have ok := weak_valid s t l (stripe u g)
  apply extend u g _ ok
  · exact fun _ _ _ _ => weak_test s (stripe u g) t l hist ok
  apply hist.barrier
  · intro c ds h
    obtain ⟨cs,b⟩ := (paint_start (width x.val.val) 2 y).resolve_left (by rw [h];simp)
    rw [← (List.cons.inj (b.symm.trans h)).1];exact le_of_lt (List.Lex.cons List.Lex.nil)
  intro e _
  rcases paint_start (width x.val.val) 2 y with r|⟨cs,r⟩
  · rw [r];exact le_of_lt List.Lex.nil
  rw [r];exact le_of_lt (List.Lex.rel (List.Lex.cons List.Lex.nil))

theorem Parts.supply {w : Layer} (a : Parts h w) : Supplied (join h w) := by
  obtain ⟨es,v⟩ := w
  obtain ⟨n,x,g,k,l⟩ := assemble a
  have b : Parts h ⟨es,.empty⟩ := ⟨a.real,a.sorted,zero_native,a.kids⟩
  obtain ⟨y,e⟩ := a.last;change v = _ at e
  have r := weak_step b.block g k (y:=y) (by rwa [← e])
  apply ((install_iff (strong n).1 a.block).mp _).1
  have z := put_split (es:=es) b.blocks.2 n h ⟨[],v⟩
  simp only [List.append_nil,put_nil,← g.2.2,e] at z
  rw [e,z];exact r

theorem put {w : Layer} (u : RealHead h) (l : Desc w.kids) (b : ∀ e ∈ w.kids, Supplied e)
    (g : ∀ e ∈ w.kids, head e ≤ h) (v : Native w.val) : Supplied (join h w) :=
  Parts.supply ⟨u,l,v,fun _ m => ⟨b _ m,g _ m⟩⟩

theorem supplied_iff : Supplied d ↔ ∃ h w, Parts h w ∧ d = join h w := by
  constructor
  · intro u
    obtain ⟨l,v,g⟩ := children u
    exact ⟨_,_,⟨real_head u,l,v,fun e m => ⟨(g e m).1,(g e m).2.2.2⟩⟩,(root_read u).1.symm⟩
  rintro ⟨_,_,k,rfl⟩;exact k.supply
end R5ZGraftBT
