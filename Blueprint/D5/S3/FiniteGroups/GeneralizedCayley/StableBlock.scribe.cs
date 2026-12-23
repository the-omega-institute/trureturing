using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GeneralizedCayley;

internal sealed class StableBlockDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GeneralizedCayley/StableBlock.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform selections in a block with an involution.",
        H("Stable Block"),
        Blocks(
            Paragraph(Text("Label each off-diagonal cell using its cyclic difference and a finite index. Choose the label for the reversed cell by transport under the involution. Diagonal cells carry their own involution.")),
            Describe.Lean(
                DescribeId.Create("cell"),
                DeclarationHandle.Create(Prefix + "Cell"),
                H("Cell"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The elements in row x whose images under j lie in row y."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reversecell"),
                DeclarationHandle.Create(Prefix + "reverseCell"),
                H("reverseCell"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An involution exchanges the cell from x to y with the cell from y to x."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pairedlabel"),
                DeclarationHandle.Create(Prefix + "pairedLabel"),
                H("pairedLabel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Label a cell using its chosen enumeration on the ordered side of a row pair and transport that labeling across the involution."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pairedlabel-reverse"),
                DeclarationHandle.Create(Prefix + "pairedLabel_reverse"),
                H("pairedLabel_reverse"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {A : Type u_1} {n : ℕ} [NeZero n] {j : A → A} (hj : Function.Involutive j) (row : A → ZMod n) (c : ℕ) (labels : (x y : ZMod n) → x ≠ y → Cell j row x y ≃ Fin c) (x y : ZMod n) (hxy : x ≠ y) (a : Cell j row x y), (pairedLabel hj row c labels y x ⋯) ((reverseCell hj row x y) a) = (pairedLabel hj row c labels x y hxy) a"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("slotof"),
                DeclarationHandle.Create(Prefix + "slotOf"),
                H("slotOf"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Read an off-diagonal offset and label or the diagonal entry associated with a point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("slotof-flip"),
                DeclarationHandle.Create(Prefix + "slotOf_flip"),
                H("slotOf_flip"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {A : Type u_1} {n : ℕ} [NeZero n] {Y : Type u_2} {j : A → A} (hj : Function.Involutive j) (row : A → ZMod n) {k : Y → Y} (c : ℕ) (labels : (x y : ZMod n) → x ≠ y → Cell j row x y ≃ Fin c) (diagonal : (x : ZMod n) → Cell j row x x ≃ Y), (∀ (x : ZMod n) (a : Cell j row x x), (diagonal x) ((reverseCell hj row x x) a) = k ((diagonal x) a)) → ∀ (a : A), slotOf hj row c labels diagonal (j a) = flipSlot n c k (slotOf hj row c labels diagonal a)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rowequiv"),
                DeclarationHandle.Create(Prefix + "rowEquiv"),
                H("rowEquiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A row is equivalent to its type of cyclic slots."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("select-stable-block"),
                DeclarationHandle.Create(Prefix + "select_stable_block"),
                H("select_stable_block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("∀ {A : Type u_1} {n : ℕ} [NeZero n] {Y : Type u_2} [Finite Y] {j : A → A} (hj : Function.Involutive j) (row : A → ZMod n) {k : Y → Y} (c : ℕ) (labels : (x y : ZMod n) → x ≠ y → Cell j row x y ≃ Fin c) (diagonal : (x : ZMod n) → Cell j row x x ≃ Y), 0 < c → (∀ (x : ZMod n) (a : Cell j row x x), (diagonal x) ((reverseCell hj row x x) a) = k ((diagonal x) a)) → Function.Involutive k → ∀ b ≤ (n - 1) * c + Nat.card Y, (b % 2 = 0 ∨ n % 2 = 0 ∨ ∃ y, k y = y) → ∃ S, Stable j S ∧ ∀ (x : ZMod n), (S ∩ {a | row a = x}).ncard = b"))),
                DescribeRole.Theorem))));
}
