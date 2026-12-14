{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.IndexedProduct
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.IndexedProduct.SetIndexed
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Constructions.IndexedProduct
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable

private
  variable
    ℓ ℓC ℓC' ℓCᴰ ℓCᴰ' ℓP ℓPᴰ : Level

open PshIso

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {X : Type ℓ}
  {P : X → Presheaf C ℓP} (Pᴰ : ∀ x → Presheafᴰ (P x) Cᴰ ℓPᴰ)
  where
  private
    module Cᴰ = Fibers Cᴰ
    module ΠPᴰ = PresheafᴰNotation Cᴰ (ΠTyPsh P)
      (ΠTyPsh (λ x → reindPshᴰNatTrans (ΠTyPsh-app P x) (Pᴰ x)))
    module Pᴰ (x : X) = PresheafᴰNotation Cᴰ (P x) (Pᴰ x)

  &ᴰPsh : Presheafᴰ (ΠTyPsh P) Cᴰ (ℓ-max ℓ ℓPᴰ)
  &ᴰPsh = ΠTyPsh (λ x → reindPshᴰNatTrans (ΠTyPsh-app P x) (Pᴰ x))

  &ᴰPsh-∫≡ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {p q : ∀ x → PresheafNotation.p[ P x ] Γ}
    {pᴰ : ΠPᴰ.p[ p ][ Γᴰ ]} {qᴰ : ΠPᴰ.p[ q ][ Γᴰ ]}
    → (∀ x → Pᴰ._∫≡_ x (pᴰ x) (qᴰ x))
    → pᴰ ΠPᴰ.∫≡ qᴰ
  &ᴰPsh-∫≡ e i .fst x = e x i .fst
  &ᴰPsh-∫≡ e i .snd x = e x i .snd

  &ᴰPsh-∫≡-app : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]}
    {p q : ∀ x → PresheafNotation.p[ P x ] Γ}
    {pᴰ : ΠPᴰ.p[ p ][ Γᴰ ]} {qᴰ : ΠPᴰ.p[ q ][ Γᴰ ]}
    → pᴰ ΠPᴰ.∫≡ qᴰ
    → ∀ x → Pᴰ._∫≡_ x (pᴰ x) (qᴰ x)
  &ᴰPsh-∫≡-app e x i .fst = e i .fst x
  &ᴰPsh-∫≡-app e x i .snd = e i .snd x

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ

  module _ {X : Type ℓ} {c : X → C.ob} (aᴰ : ∀ x → Cᴰ.ob[ c x ]) where
    &TyᴰSpec : Presheafᴰ (ΠTyPsh (λ x → C [-, c x ])) Cᴰ (ℓ-max ℓ ℓCᴰ')
    &TyᴰSpec = &ᴰPsh (λ x → Cᴰ [-][-, aᴰ x ])

    &Tyᴰ : ΠTy C c → Type _
    &Tyᴰ = UniversalElementᴰ Cᴰ _ &TyᴰSpec

  IndexedProductsᴰ : IndexedProducts C ℓ → Type _
  IndexedProductsᴰ {ℓ = ℓ} &s =
    ∀ (X : hSet ℓ) {c : ⟨ X ⟩ → C.ob} (aᴰ : ∀ x → Cᴰ.ob[ c x ])
      → &Tyᴰ aᴰ (&s X c)

  module _ {X : Type ℓ} {c : C.ob} (aᴰ : X → Cᴰ.ob[ c ]) where
    &TyⱽSpec : Presheafⱽ c Cᴰ (ℓ-max ℓ ℓCᴰ')
    &TyⱽSpec = ΠTyPsh (λ x → Cᴰ [-][-, aᴰ x ])

    &Tyⱽ : Type _
    &Tyⱽ = Representableⱽ Cᴰ c &TyⱽSpec

  IndexedProductsⱽ : (ℓ : Level) → Type _
  IndexedProductsⱽ ℓ = ∀ (X : hSet ℓ) {c : C.ob} (aᴰ : ⟨ X ⟩ → Cᴰ.ob[ c ])
    → &Tyⱽ aᴰ

module &TyᴰNotation {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {X : Type ℓ} {c : X → C .Category.ob} {aᴰ : ∀ x → Categoryᴰ.ob[_] Cᴰ (c x)}
  (Πc : ΠTy C c) (&ᴰaᴰ : &Tyᴰ Cᴰ aᴰ Πc)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ
    module Πc = ΠTyNotation c Πc
    module ueᴰ = UniversalElementᴰNotation Cᴰ (ΠTyPsh (λ x → C [-, c x ]))
      (&TyᴰSpec Cᴰ aᴰ) &ᴰaᴰ

  vertᴰ : Cᴰ.ob[ Πc.vertex ]
  vertᴰ = &ᴰaᴰ .fst

  appᴰ : ∀ x → Cᴰ [ Πc.app x ][ vertᴰ , aᴰ x ]
  appᴰ = ueᴰ.elementᴰ

  ldaᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : ∀ x → C [ Γ , c x ]}
    → (∀ x → Cᴰ [ f x ][ Γᴰ , aᴰ x ])
    → Cᴰ [ Πc.lda f ][ Γᴰ , vertᴰ ]
  ldaᴰ = ueᴰ.introᴰ

  &βᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : ∀ x → C [ Γ , c x ]}
    → (fᴰ : ∀ x → Cᴰ [ f x ][ Γᴰ , aᴰ x ])
    → ∀ x → (ldaᴰ fᴰ Cᴰ.⋆ᴰ appᴰ x) Cᴰ.∫≡ fᴰ x
  &βᴰ fᴰ x =
    Cᴰ.reind-filler _
    ∙ &ᴰPsh-∫≡-app (λ x → Cᴰ [-][-, aᴰ x ]) (ueᴰ.∫βᴰ fᴰ) x

  &ηᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , Πc.vertex ]}
    → (fᴰ : Cᴰ [ f ][ Γᴰ , vertᴰ ])
    → fᴰ Cᴰ.∫≡ ldaᴰ (λ x → fᴰ Cᴰ.⋆ᴰ appᴰ x)
  &ηᴰ fᴰ =
    ueᴰ.∫ηᴰ fᴰ
    ∙ ueᴰ.cong-introᴰ
        (&ᴰPsh-∫≡ (λ x → Cᴰ [-][-, aᴰ x ]) (λ x → sym (Cᴰ.reind-filler _)))

  cong-ldaᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f g : ∀ x → C [ Γ , c x ]}
    {fᴰ : ∀ x → Cᴰ [ f x ][ Γᴰ , aᴰ x ]} {gᴰ : ∀ x → Cᴰ [ g x ][ Γᴰ , aᴰ x ]}
    → (∀ x → fᴰ x Cᴰ.∫≡ gᴰ x)
    → ldaᴰ fᴰ Cᴰ.∫≡ ldaᴰ gᴰ
  cong-ldaᴰ e = ueᴰ.cong-introᴰ (&ᴰPsh-∫≡ (λ x → Cᴰ [-][-, aᴰ x ]) e)

  &extᴰ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f g : C [ Γ , Πc.vertex ]}
    {fᴰ : Cᴰ [ f ][ Γᴰ , vertᴰ ]} {gᴰ : Cᴰ [ g ][ Γᴰ , vertᴰ ]}
    → (∀ x → (fᴰ Cᴰ.⋆ᴰ appᴰ x) Cᴰ.∫≡ (gᴰ Cᴰ.⋆ᴰ appᴰ x))
    → fᴰ Cᴰ.∫≡ gᴰ
  &extᴰ {fᴰ = fᴰ} {gᴰ} e = &ηᴰ fᴰ ∙ cong-ldaᴰ e ∙ sym (&ηᴰ gᴰ)

module IndexedProductsᴰNotation {C : Category ℓC ℓC'}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  (&s : IndexedProducts C ℓ) (&sᴰ : IndexedProductsᴰ Cᴰ &s)
  where
  &ᴰ : ∀ (X : hSet ℓ) {c : ⟨ X ⟩ → C .Category.ob}
    → (∀ x → Categoryᴰ.ob[_] Cᴰ (c x))
      → Categoryᴰ.ob[_] Cᴰ (&s X c .UniversalElement.vertex)
  &ᴰ X aᴰ = &sᴰ X aᴰ .fst

  module _ (X : hSet ℓ) {c : ⟨ X ⟩ → C .Category.ob}
    {aᴰ : ∀ x → Categoryᴰ.ob[_] Cᴰ (c x)} where
    open &TyᴰNotation (&s X c) (&sᴰ X aᴰ) hiding (vertᴰ) public

module &TyⱽNotation {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {X : Type ℓ} {c : C .Category.ob} {aᴰ : X → Categoryᴰ.ob[_] Cᴰ c}
  (&ⱽaᴰ : &Tyⱽ Cᴰ aᴰ)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ

  vertⱽ : Cᴰ.ob[ c ]
  vertⱽ = &ⱽaᴰ .fst

  ldaⱽ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , c ]}
    → (∀ x → Cᴰ [ f ][ Γᴰ , aᴰ x ])
    → Cᴰ [ f ][ Γᴰ , vertⱽ ]
  ldaⱽ = &ⱽaᴰ .snd .nIso (_ , _ , _) .fst

  _⋆appⱽ_ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , c ]}
    → Cᴰ [ f ][ Γᴰ , vertⱽ ] → ∀ x → Cᴰ [ f ][ Γᴰ , aᴰ x ]
  fᴰ ⋆appⱽ x = &ⱽaᴰ .snd .trans .PshHom.N-ob (_ , _ , _) fᴰ x

  appⱽ : ∀ x → Cᴰ [ C.id ][ vertⱽ , aᴰ x ]
  appⱽ x = Cᴰ.idᴰ ⋆appⱽ x

  &βⱽ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , c ]}
    → (fᴰ : ∀ x → Cᴰ [ f ][ Γᴰ , aᴰ x ])
    → ∀ x → ldaⱽ fᴰ ⋆appⱽ x ≡ fᴰ x
  &βⱽ fᴰ = funExt⁻ (&ⱽaᴰ .snd .nIso (_ , _ , _) .snd .fst fᴰ)

  &ηⱽ : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : C [ Γ , c ]}
    → (fᴰ : Cᴰ [ f ][ Γᴰ , vertⱽ ])
    → fᴰ ≡ ldaⱽ (fᴰ ⋆appⱽ_)
  &ηⱽ fᴰ = sym (&ⱽaᴰ .snd .nIso (_ , _ , _) .snd .snd fᴰ)

module IndexedProductsⱽNotation {C : Category ℓC ℓC'}
  {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  (&sⱽ : IndexedProductsⱽ Cᴰ ℓ)
  where
  &ⱽ : ∀ (X : hSet ℓ) {c : C .Category.ob}
    → (⟨ X ⟩ → Categoryᴰ.ob[_] Cᴰ c) → Categoryᴰ.ob[_] Cᴰ c
  &ⱽ X aᴰ = &sⱽ X aᴰ .fst

  module _ (X : hSet ℓ) {c : C .Category.ob} {aᴰ : ⟨ X ⟩ → Categoryᴰ.ob[_] Cᴰ c}
    where
    open &TyⱽNotation (&sⱽ X aᴰ) hiding (vertⱽ) public
