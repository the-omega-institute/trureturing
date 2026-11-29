using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class SinglePartnerMultiplicityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/SinglePartnerMultiplicity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many depth changes at base three can give the same one-partner count ratio?",
        H("An observation with arbitrarily many compatible changes"),
        Blocks(
            Paragraph(Text("A primary component has exponent k and initial depth t. " +
                "Write n = k − t for the positive distance to the exponent. " +
                "Comparing the one-partner counts before and after a unit increase gives a rational reading.")),
            Describe.Lean(DescribeId.Create("many-distances-one-ratio"),
                DeclarationHandle.Create(Module + ".arbitrarily_many_distances"),
                H("One value at many distinct positive distances"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each requested count m, the distances 1, 3, …, 2m − 1 " +
                    "admit nonnegative starting depths with one shared reading. The proof chooses " +
                    "the common rational value explicitly. Powers of three modulo four make all " +
                    "constructed starting depths integers. The Lean statement uses the arithmetic " +
                    "ratio derived from the primary carry law."))))),
        []));
}
