using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.FuzzyMetric;

internal sealed class NonStrongCauchyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict fuzzy contractivity in a non-strong space",
        H("Strict fuzzy contractivity in a non-strong space"),
        Blocks(
            Paragraph(Text("Xu, Ji and Qiu ask whether strongness is necessary for strict fuzzy "
                + "contractivity to imply the Cauchy property in Problem 4 of arXiv:2609.03372v1. "
                + "Use the three points 0, 1 and 2 with similarity t divided by t plus the "
                + "squared difference of the two real coordinates.")),
            Describe.Lean(
                DescribeId.Create("non-strong-cauchy-problem-four"),
                DeclarationHandle.Create("D5/S3/Topology/FuzzyMetric/NonStrongCauchy.problem4"),
                H("A three-point space for product and Łukasiewicz"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The three-point similarity is a George–Veeramani fuzzy metric "
                        + "for both product and Łukasiewicz. Both same-time triangle laws fail. "
                        + "For every admissible control and every strictly fuzzy-contractive "
                        + "sequence, all terms from index two equal the term at index two and "
                        + "the sequence is Cauchy.")),
                    Paragraph(Text("The two-term weighted Cauchy–Schwarz inequality bounds the "
                        + "combined squared separation divided by the combined time. After "
                        + "taking reciprocals this gives the product triangle for all positive "
                        + "real input times. Łukasiewicz is bounded by product on the unit square. "
                        + "At the triple (0,1,2), the product bound fails at time one with "
                        + "1/5 < 1/4. The Łukasiewicz bound fails at time three with 3/7 < 1/2.")),
                    Paragraph(Text("The adjacent time-one similarities are 1/5, 1/2 or 1. "
                        + "Contractivity strictly increases each value below 1 and keeps 1 fixed. "
                        + "Thus the third adjacent value is 1 and stays 1 thereafter. "
                        + "The diagonal axiom makes the sequence constant on the resulting tail."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("xu-ji-qiu-2026-fuzzy-metric-problem-4"),
                    ResolutionKind.Proved)))));
}
