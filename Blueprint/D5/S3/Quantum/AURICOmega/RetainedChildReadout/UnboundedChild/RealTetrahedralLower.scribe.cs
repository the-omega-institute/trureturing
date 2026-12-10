using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class RealTetrahedralLowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A denominator lower bound for two real-rational child levels",
        H("A denominator lower bound for two real-rational child levels"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-real-denominator-lower"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RealTetrahedralLower.real_two_level_density_error_lower"),
                H("The two-level real reading stays at distance at least one over ninety-six squared budgets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The real-rational input has two child levels. It has trace one, its complexification is positive semidefinite, and every entry has a common denominator d between one and the budget D. The total variation distance from the tetrahedral endpoint is at least one divided by ninety-six times D squared.")),
                    Paragraph(Text("Complexification preserves the reading and places it on a common integer grid with positive denominator at most d squared. The exact two-level obstruction supplies a cell where the readings differ. The target cell is an integer multiple of one over ninety-six, so clearing the two denominators gives the stated separation. Equal total mass makes the single-cell separation a lower bound for total variation."))),
                DescribeRole.Theorem))));
}
