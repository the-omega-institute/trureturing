using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellDensityVariationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Variation of the Cauchy time density",
        H("Variation of the Cauchy time density"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-cell-density-log-l1-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/Hankel/CauchyCellDensityVariation.density_L1_scale_bound"),
                H("The L¹ density distance has a logarithmic bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease")),
                Blocks(Paragraph(Text("The L¹ norm of the derivative at width b is 2/(eb). " +
                    "The scalar fundamental theorem of calculus and Tonelli give the logarithmic bound."))),
                DescribeRole.Theorem))));
}
