using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class FourCertificateSupportDocument : IScribeDocumentDefinition
{

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sparse reciprocal polynomial bridges for the arity-four certificate.",
        H("Sparse reciprocals and power substitution"),
        Blocks(
            Paragraph(Text("Each shifted spectral term is a monomial. The kernel compares the sparse terms after stretching by the stride, with multiplicities preserved when exponents coincide. Integral reversal commutes with stretching by a positive stride because the degree and each exponent scale by the same factor. The power substitution over the residue ring then sends the compressed Bézout identity to the symbolic one.")),
            Paragraph(Text("In the checker, evaluation at one bounds the coefficients of both sides of the integral Bézout identity. Each coefficient fits within a radix digit. Equality at the radix proves equality of polynomials, and reducing the identity modulo the witness prime proves coprimality.")),
            Describe.Lean(
                DescribeId.Create("four-coprime"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateSupport.four_coprime"),
                H("Coprimality after stretching"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Id("H"), F.Sp, F.Rightarrow, F.Sp, F.Id("C")))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("H gives the ordered triple, positive stride, sparse term permutation and compressed modular reciprocal coprimality. C gives coprimality of the reductions of the symbolic four-factor numerator and its integral reverse."))),
                DescribeRole.Theorem))));
}
