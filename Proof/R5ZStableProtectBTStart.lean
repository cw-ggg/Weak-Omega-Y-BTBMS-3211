import R5ZStableProtectBTDefer
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 与原件的地址接口分开。可由具体来源直接给出本根短段的局部条件。 -/
structure Seed (A : Stack) (b : Column) (D : Forest) : Prop where
  start : Start A b D
  en : Entrance A b D
  rank : Ranked (A.length+1) D.cols
  order : Orderly (A.length+1) D
  store : Store A b D
  old : FourthRows A (b::D.cols)

theorem address (frame : Frame E) (top : TopTwo E) (ends : Ends E) (st : StackAt E o A)
    (get : E.colAt o = some b) (pub : Public (A ++ [b]) A.length) : Seed A b (Phys.body E o) := by
  have path := frame.path
  have route := frame.last.route path
  have sorted : Ordered E := sorted_row path.2.2.1
  have height := heightAt path sorted frame.sib top route
  have inner := innerAt height st get
  have f := fitAt path sorted st get
  have ord := sorted o
  rw [← st.equation get] at ord
  have slots := slotsAt ends st get
  obtain ⟨cap,n⟩ := ends _ _ _ st get pub
  have se : Sealed (A ++ [b]) (Phys.body E o) := by
    rw [← unpack (Phys.body E o)]
    apply sealSites
    intro P c T e
    obtain ⟨r,y,g,j⟩ := atSite st get e
    refine ⟨slotsAt ends y g,fun a u m => ?_⟩
    have v := (ends _ _ _ y g u).2
    rw [j] at v;exact trimNext v a u m
  have low : Local A (b::(Phys.body E o).cols) := by
    have h := seal_cons.mpr ⟨slots,n,by rw [unpack];exact se⟩
    cases h with | node l _ => exact l
  have host : Host A b := ⟨st.sound path.1 get,ord,pub,slots⟩
  refine ⟨⟨host,⟨f,se,cap⟩,low,pay_iff.mpr (interior_limits f.2 inner)⟩,⟨?_,?_⟩,rankAt frame.sib st get,
    path.order st get,store_at path frame.sib frame.last st get,fourth_at frame.fourth st get⟩
  · apply ceilingsAt path sorted (route.after path sorted) st get
    intro P c T e u
    obtain ⟨r,y,g,j⟩ := atSite st get e
    have v := (ends _ _ _ y g u).1
    rw [j] at v;exact trimCap v
  apply nestedAt path _ st get
  intro r S l y a p F m head B c H v q G u
  obtain ⟨i,t⟩ := List.mem_iff_getElem?.mp u
  exact bareAt (i:=i) path sorted frame.sib height y a m head v (by rw [PhysBT.parent,priceRow,List.getElem?_map,t];rfl)

theorem start_log (body : PhysBT.body A.length D.cols = D) (seed : Seed A b D) (check : VisitCheck A b D) :
    ∃! L, execute A b D = some L ∧ Finished A b D L ∧ Versions A b D L ∧
      RowsOK (A ++ [b]) (finalBody A.length D L) ∧
      ∀ F, Descend A b (finalBody A.length D L) (menu A.length (finalBody A.length D L)) F ↔ F = D := by
  obtain ⟨st,en,l,j,store,old⟩ := seed
  have init : InitialAt A b D := ⟨st,en,l,j,exact_rows st.host st.entry.fit check.1⟩
  obtain ⟨L,e,f⟩ := init.total
  have ph := HistLocal.physical st en l store e
  refine ⟨_,⟨e,f,versions st.host ph e old,start_rows init store old (reach_end .start e),
    local_rebuild st.host ph e ?_ (check.2 _ e)⟩,fun _ v => Option.some.inj (v.1.symm.trans e)⟩
  intro s m
  have u := (check.1 s m [] D.cols A b rfl (List.append_nil _) st.host.active).2
  rw [body] at u;exact u

theorem entry_head (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (top : TopTwo (decodeHead d)) (ends : Ends (decodeHead d))
    (st : StackAt (decodeHead d) o A) (get : (decodeHead d).colAt o = some b)
    (pub : Public (A ++ [b]) A.length) (v : VisitCheck A b (Phys.body (decodeHead d) o)) :
    let D := Phys.body (decodeHead d) o
    ∃! L, execute A b D = some L ∧ Finished A b D L ∧ Versions A b D L ∧
      RowsOK (A ++ [b]) (finalBody A.length D L) ∧
      ∀ F, Descend A b (finalBody A.length D L) (menu A.length (finalBody A.length D L)) F ↔ F = D := by
  apply start_log _ (address (native_frame (decode_std u h f)) top ends st get pub) v
  have y : stays A.length = PhysBT.below A.length := by
    funext a;cases a with
    | nil => rfl
    | cons a W => cases a;rfl
  rw [Phys.body,segment,← st.len,y];exact body_twice _ _
end R5ZStableProtectBT
