using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class FourCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact modular evidence for the bounded four-factor classifier.",
        H("Finite reciprocal certificates for four complete graphs"),
        Blocks(
            Paragraph(Text("The index covers exactly the admissible shifted orders with gcd one. It enumerates the sorted box with upper bounds 5, 9, 30 and 1010, using the dominance inequality and the selected rational floor. Each index occurs in a typed witness row.")),
            Paragraph(Text("For 2072 quadruples the certificate uses a prime dividing the fourth shifted order. These entries share 871 checked triple and prime witnesses. The 689 residual quadruples use quartic reciprocal Bézout identities. For each certificate the kernel checks the sparse formula and expands both the compressed numerator and its integral reciprocal by the same power substitution. Reduction modulo the witness prime follows integral reversal, including when the reduced reciprocal has smaller degree.")),
            Describe.Lean(
                DescribeId.Create("four-certificate-evidence"),
                DeclarationHandle.Create(Module + ".fourCertificateEvidence"),
                H("Modular evidence for every admissible quadruple"),
                StatementSource.FromAuthor(F.Disp(F.Id("C"))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("C is FourCertificateEvidence. Its alternatives are a checked triple reciprocal pair at a prime dividing the fourth shifted order, and a checked quartic reciprocal pair at a prime."))),
                DescribeRole.Theorem))));
}
