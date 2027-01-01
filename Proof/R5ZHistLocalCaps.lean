import R5ZHistLocalBare
/-! 原生入口只加查公用水平列的真实首额界。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem native_attachment (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b) :
    Attachment A.length F := by
  refine ⟨inner_frame (std_inL std).2.1 st get m,fun head => letter_lower (A.length+1) _ ?_ 0⟩
  intro B c G v q H u
  obtain ⟨i,y⟩ := List.mem_iff_getElem?.mp u
  exact bare_place (i := i) std st get m head v (by rw [PhysBT.parent,priceRow,List.getElem?_map,y];rfl)

theorem native_nested (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Nested (A.length+1) (Phys.body E o) := by
  rw [show A.length+1=(A ++ [b]).length by simp]
  rintro P a H v ⟨p,F⟩ m
  obtain ⟨y,f,g,_⟩ := actual_place st get (List.prefix_refl _) v
  rw [← List.length_append]
  exact native_attachment std f g m

theorem native_entrance (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (caps : Caps (A ++ [b]) (Phys.body E o).cols) : Entrance A b (Phys.body E o) :=
  ⟨native_ceilings std st get caps,native_nested std st get⟩

theorem complete_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E o))
    (se : Sealed A (forest (b::(Phys.body E o).cols))) (top : Tops (A.length+1) (Phys.body E o))
    (caps : Caps (A ++ [b]) (Phys.body E o).cols) (run : execute A b (Phys.body E o) = some L) :
    Physical A b (Phys.body E o) L :=
  physical_native std st get active cap se top (native_entrance std st get caps) run

theorem inverse_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E o))
    (se : Sealed A (forest (b::(Phys.body E o).cols))) (top : Tops (A.length+1) (Phys.body E o))
    (caps : Caps (A ++ [b]) (Phys.body E o).cols) (run : execute A b (Phys.body E o) = some L)
    (old : L.IsChain (fun _ u => AtCrown A b u)) :
    Finished A b (Phys.body E o) L ∧ ∀ t ∈ L, Returns A b (Phys.body E o) (log A.length L) t.new :=
  actual_native std st get active cap se top (native_entrance std st get caps) run old

end R5Z.HistLocal
