using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliMatchingKrausUpperDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An upper bound on the singlet matching gap for finite Kraus families.",
        H("Upper bound on the singlet matching gap"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-kraus-matching-upper"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingKrausUpper.kraus_matching_upper"),
                H("The bound for a finite trace-preserving Kraus family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a finite trace-preserving two-qubit Kraus family and a Bell label t. "
                        + "If p and r are the marginals of its trace-squared Pauli weight table, "
                        + "the Born probability for a singlet input to exit at t, minus "
                        + "the sum over i of min(p(i), r(i XOR t)), is at most 3(1 + √129)/64.")),
                    Paragraph(Text(
                        "Select the smaller marginal at each label and split the resulting cut penalty "
                        + "by Bell displacement. Singleton cuts and their complements reduce to the "
                        + "sharp scalar ellipse bound. Two-element cuts give an upper bound of 9/16. Empty or full "
                        + "cuts give a nonpositive difference."))),
                DescribeRole.Theorem)),
        []));
}
