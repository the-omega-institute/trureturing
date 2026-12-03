using System.Collections.Generic;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Polynomials.BoothVraciuDeterminant;

internal sealed class Factors0To17Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/";
    private const string Module = Prefix + "Factors0To17";
    private const int First = 0;
    private const int Last = 17;

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Row swaps and triangular factors for evaluations of the fixed parity-zero polynomial.",
        H($"Determinant certificates for inputs {First} through {Last}"),
        Blocks(
            Describe.Remark(
                DescribeId.Create("certificate-record"),
                DeclarationHandle.Create(Module + ".Certificate"),
                H("Certificate record"),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The swaps field is a list of ordered pairs of zero-based row indices "
                        + "of type Fin 20. The lower and upper fields are arrays of arrays "
                        + "of naturals holding the triangular factor entries. The value "
                        + "field is a natural holding the determinant residue.")))),
            Paragraph(Text($"For each integer t from {First} through {Last}, "),
                Text("the corresponding certificate has type "),
                Ref(Prefix + "Factors0To17.Certificate"),
                Text(" and supplies the row swaps, triangular factors and determinant residue "
                    + "used by the checker for the evaluation at t.")),
            CertificateLinks())));

    private static DocumentBlock CertificateLinks()
    {
        var links = new List<Inline>();
        for (var sample = First; sample <= Last; sample++)
        {
            if (sample > First)
                links.Add(Text(", "));
            links.Add(Ref($"{Module}.certificate{sample}"));
        }
        return Paragraph([.. links]);
    }
}
