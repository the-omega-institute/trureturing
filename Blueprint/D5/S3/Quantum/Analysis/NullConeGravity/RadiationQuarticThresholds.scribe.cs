using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class RadiationQuarticThresholdsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered sign changes exhaust the positive root multiset when they saturate the Descartes bound.",
        H("Positive root isolation for the radiation quartic discriminant"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("saturated-descartes-brackets"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/RadiationQuarticThresholds.isolation_sound"),
                H("Root isolation from saturated Descartes brackets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A certificate on a nonzero real polynomial consists of ordered disjoint intervals with nonnegative lower endpoints and strictly opposite endpoint signs. The number of intervals is at least the coefficient sign variation count.")),
                    Paragraph(Text("Continuity gives an interior root in each interval. The ordering makes the chosen roots distinct, and Descartes' rule bounds the size of the full positive root multiset by the number chosen. Thus each bracket contains exactly one simple root, and every positive root is listed.")),
                    Paragraph(Text("The included degree-fifteen radiation discriminant instance uses rational endpoints 0.109821495 and 0.109821498, 0.112300853 and 0.112300857, and 9.324965481 and 9.324965484. Its bracket signs and three coefficient sign variations are computed exactly."))),
                DescribeRole.Theorem)
        ), []));
}
