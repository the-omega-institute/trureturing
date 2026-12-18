using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class RootBranchesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Power-series root branches.",
        H("Power-series root branches"),
        Blocks(Describe.Lean(
            DescribeId.Create("existsunique-eval-eq-zero-of-simple-root"),
            DeclarationHandle.Create("D5/S3/LinearAlgebra/Matrix/Toeplitz/RootBranches.existsUnique_eval_eq_zero_of_simple_root"),
            H("Power-series root branches"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences")),
            Blocks(Paragraph(Text("A simple root of the constant-coefficient polynomial lifts uniquely over the power-series ring when its derivative is a unit. Translating the root and reversing the resulting polynomial reduces this to the monic Hensel theorem. The branch construction applies it to the distant roots and to the rescaled near-root cluster."))),
            DescribeRole.Theorem))));
}
