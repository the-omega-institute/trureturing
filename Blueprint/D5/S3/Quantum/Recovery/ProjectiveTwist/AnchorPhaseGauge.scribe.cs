using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class AnchorPhaseGaugeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Anchored triangle products determine the Gram gauge",
        H("Anchored triangle products determine the Gram gauge"), Blocks(
            Describe.Lean(DescribeId.Create("rootfree-metric-triangles"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/AnchorPhaseGauge.unnormalized_anchor_iff_gauge"),
                H("Root-free anchor tests are equivalent to one gauge"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take two Hermitian tables, positive normalization scales whose squares are the metric table diagonal, unit target diagonal, matching normalized moduli and a nonzero anchor row. Cross-multiplication cancels every normalization root. The anchor-edge ratios give the unit gauge, and the anchored triangle equalities determine every entry, including zero off-anchor edges. For four labels, the three unordered pairs of distinct nonanchor labels suffice. Diagonal and modulus equalities handle repeated labels and Hermitian conjugation reverses the remaining pairs."))), DescribeRole.Theorem))));
}
