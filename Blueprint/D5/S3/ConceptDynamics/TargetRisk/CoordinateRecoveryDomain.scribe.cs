using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.TargetRisk;

internal sealed class CoordinateRecoveryDomainDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/TargetRisk/CoordinateRecoveryDomain.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact size of a finite Cartesian domain carrying a surjective label recoverable from every coordinate.",
        H("Maximum domain for coordinatewise label recovery"),
        Blocks(
            Describe.Lean(DescribeId.Create("coordinate-recovery-domain-recoverable"),
                DeclarationHandle.Create(Owner + "Recoverable"), H("Separate coordinate decoders"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The label is surjective on a finite subset of the product. Each coordinate has its own decoder to the common label set."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coordinate-recovery-domain-capacity"),
                DeclarationHandle.Create(Owner + "capacity"), H("Capacity of the reduced product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a label set of size r, an alphabet of size a contributes the factor (a − r) + 1 with natural subtraction. Take the product of the factors and add r − 1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coordinate-recovery-domain-bound"),
                DeclarationHandle.Create(Owner + "card_le"), H("Every recoverable domain obeys the bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a finite coordinate index, finite alphabets, and a finite label set, the domain size is at most the reduced-product capacity. An empty label set forces the domain to be empty.")),
                    Paragraph(Text("Choose one full representative for each label. On each coordinate collapse the representative symbols to a single marker and keep the other symbols. A compressed word with a surviving symbol recovers its label through that symbol's coordinate decoder. The label then restores each erased marker. Words consisting entirely of markers are distinguished by their labels."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coordinate-recovery-domain-attainment"),
                DeclarationHandle.Create(Owner + "attainment_iff"), H("Sharpness and alphabet size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a nonempty finite coordinate index, finite alphabets, and a nonempty finite label set, a surjective, independently decodable domain of the stated capacity exists exactly when each alphabet has at least as many symbols as there are labels. Each decoder is onto because the label is onto.")),
                    Paragraph(Text("Reserve a distinct symbol for every label in every alphabet. One distinguished label takes the entire product of the surplus symbols together with its own reserved symbol on every axis. Each other label takes the single word of its reserved symbols. A nonempty index distinguishes those words. With zero coordinates there is just one word, so a surjective nonempty label must be a singleton. An empty label set forces an empty domain, whereas the displayed capacity is positive."))),
                DescribeRole.Theorem)),
        []));
}
