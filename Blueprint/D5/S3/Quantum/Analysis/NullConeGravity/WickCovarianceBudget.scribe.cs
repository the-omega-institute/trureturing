using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class WickCovarianceBudgetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The total finite Wick covariance variance has a sharp balanced minimum.",
        H("The joint Wick variance budget"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("wick-covariance-budget"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/WickCovarianceBudget.wick_budget"),
                H("The exact minimum and equality case"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On selected finite modes, two nonnegative covariance quadratic forms and their diagonal uncertainty products determine the joint Wick cost. The objective includes the two squared covariance matrix norms with factor two and the two quadratic terms from nonzero means with factor four.")),
                    Paragraph(Text("Subtract the sum of squared commutator magnitudes. Each row of the difference splits into an off-diagonal square sum, twice the squared diagonal imbalance, and the nonnegative uncertainty-product surplus. The two quadratic mean terms are also nonnegative.")),
                    Paragraph(Text("Equality forces both covariance arrays to agree on the cutoff with the balanced diagonal matrix. Its strictly positive diagonal then forces both means to vanish there. Choosing the two balanced diagonal matrices and zero means attains the bound. This is the finite covariance-budget statement used by the separate strain and vorticity Wick-square estimate."))),
                DescribeRole.Theorem)
        ), []));
}
