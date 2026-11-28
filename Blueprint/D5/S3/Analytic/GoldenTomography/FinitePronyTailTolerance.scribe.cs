using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class FinitePronyTailToleranceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can positive-order Prony moments resolve an atom near zero?",
        H("Sharp error threshold after omitting moment zero"),
        Blocks(Describe.Lean(DescribeId.Create("prony-tail-shared-error"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/GoldenTomography/FinitePronyTailTolerance.prony_tail_shared_error_iff"),
            H("Shared error for an added atom"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Add an atom of nonnegative weight w at a real node q in [0, 1] "
                    + "to a finite real Prony family. A single sequence lies within absolute "
                    + "error ε of each family's moments at every positive order exactly when "
                    + "wq is at most twice ε.")),
                Paragraph(Text("At order one the admissible intervals must intersect, so their "
                    + "centers differ by at most twice ε. At every later order the gap decreases "
                    + "or stays constant. The midpoint sequence achieves the lower bound.")),
                Paragraph(Text("In the scalar example in Omega Unification, Chapter 14, "
                    + "an added pole q near zero has constant positive weight. Its contribution "
                    + "to the positive-order moments goes to zero, while its contribution "
                    + "to the withheld Schur response at frequency one stays bounded below."))),
            DescribeRole.Theorem)),
        []));
}
