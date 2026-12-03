using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class InvolutionSelectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/InvolutionSelection.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Invariant finite selections and cyclic difference classes.",
        H("Involution Selection"),
        Blocks(
            Paragraph(Text("An invariant finite set is a union of fixed points and two-element orbits. In the cyclic model, nonzero offsets reverse by negation, and the offset of order two exists exactly when the number of rows is even.")),
            Describe.Lean(
                DescribeId.Create("stable"),
                DeclarationHandle.Create(Prefix + "Stable"),
                H("Stable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Membership in the set is preserved in both directions by applying j."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("even-of-fixed-free"),
                DeclarationHandle.Create(Prefix + "even_of_fixed_free"),
                H("even_of_fixed_free"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {X : Type u_1} [Finite X] {j : X → X}, Function.Involutive j → ∀ {S : Set X}, Stable j S → (∀ x ∈ S, j x ≠ x) → S.ncard % 2 = 0"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("invariant-subset-iff"),
                DeclarationHandle.Create(Prefix + "invariant_subset_iff"),
                H("invariant_subset_iff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {X : Type u_1} [Finite X] {j : X → X}, Function.Involutive j → ∀ {S : Set X}, Stable j S → ∀ (k : ℕ), (∃ T ⊆ S, Stable j T ∧ T.ncard = k) ↔ k ≤ S.ncard ∧ (k % 2 = 0 ∨ ∃ x ∈ S, j x = x)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("offset"),
                DeclarationHandle.Create(Prefix + "Offset"),
                H("Offset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The subtype of nonzero elements of ZMod n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("flipoffset"),
                DeclarationHandle.Create(Prefix + "flipOffset"),
                H("flipOffset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Negate the nonzero offset."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("flipoffset-involutive"),
                DeclarationHandle.Create(Prefix + "flipOffset_involutive"),
                H("flipOffset_involutive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ (n : ℕ), Function.Involutive (flipOffset n)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("card-offset"),
                DeclarationHandle.Create(Prefix + "card_offset"),
                H("card_offset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ (n : ℕ) [NeZero n], Nat.card (Offset n) = n - 1"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("offset-fixed-iff"),
                DeclarationHandle.Create(Prefix + "offset_fixed_iff"),
                H("offset_fixed_iff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ (n : ℕ) [NeZero n], (∃ x, flipOffset n x = x) ↔ n % 2 = 0"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("slot"),
                DeclarationHandle.Create(Prefix + "Slot"),
                H("Slot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A slot consists of a nonzero offset with a label in Fin c, or a diagonal entry in Y."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("flipslot"),
                DeclarationHandle.Create(Prefix + "flipSlot"),
                H("flipSlot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reverse a nonzero offset with its label unchanged, or apply j to a diagonal entry."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("flipslot-involutive"),
                DeclarationHandle.Create(Prefix + "flipSlot_involutive"),
                H("flipSlot_involutive"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ (n : ℕ) {Y : Type u_1} (c : ℕ) {j : Y → Y}, Function.Involutive j → Function.Involutive (flipSlot n c j)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("card-slot"),
                DeclarationHandle.Create(Prefix + "card_slot"),
                H("card_slot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ (n : ℕ) [NeZero n] {Y : Type u_1} [Finite Y] (c : ℕ), Nat.card (Slot n c Y) = (n - 1) * c + Nat.card Y"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stable-slots"),
                DeclarationHandle.Create(Prefix + "stable_slots"),
                H("stable_slots"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ (n : ℕ) [NeZero n] {Y : Type u_1} [Finite Y] (c : ℕ), 0 < c → ∀ {j : Y → Y}, Function.Involutive j → ∀ (b : ℕ), (∃ T, Stable (flipSlot n c j) T ∧ T.ncard = b) ↔ b ≤ (n - 1) * c + Nat.card Y ∧ (b % 2 = 0 ∨ n % 2 = 0 ∨ ∃ y, j y = y)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finish"),
                DeclarationHandle.Create(Prefix + "finish"),
                H("finish"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Add the offset to the row label for an off-diagonal slot. A diagonal slot stays at the same row."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reverseslot"),
                DeclarationHandle.Create(Prefix + "reverseSlot"),
                H("reverseSlot"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Move to the endpoint row and reverse the slot."))),
                DescribeRole.Definition))));
}
