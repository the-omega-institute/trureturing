using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Polynomials.BoothVraciuDeterminant;

internal sealed class RefutationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/boothvraciu2026lefschetzmatrices");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonzero 83rd forward difference contradicts the predicted determinant degree of 82.",
        H("A counterexample to Booth and Vraciu's determinant degree formula"),
        Blocks(
            Paragraph(Text(
                "Equations (10) and (11) of arXiv:2612.00554v1 define a 2L by 2L polynomial "
                    + "matrix with a fixed parity parameter ε in {0, 1}. Use one-based indices i and j. "
                    + "Write B(x,k) for the falling-factorial binomial polynomial divided by k!, "
                    + "with B(x,k)=0 for k<0. For j≤2L−a₃ the entries are B(t,i−j+K) when i≤L "
                    + "and B(t,j−i+L−K) when i>L. Otherwise put ℓ=j−(2L−a₃+1). The entries "
                    + "are (−1)^(L−K+i−ℓ) B(t+L−i+ℓ,a₃−1) when i≤L and "
                    + "(−1)^(i−K−ℓ+ε) B(2L−i+ℓ,a₃−1) when i>L.")),
            Paragraph(Text(
                "The claim is that for every K,a₃≥1 and K+a₃≤L≤2K, and each ε in {0, 1}, "
                    + "the determinant polynomial has degree L²−a₃δ+max(0,δ−K+2a₃−3), "
                    + "where δ=L−K. The formal claim uses rational coefficients and natural degree. "
                    + "At (K,L,a₃,ε)=(5,10,5,0) both bounds on L are equalities, and the "
                    + "predicted degree is 100−25+7=82.")),
            Describe.Lean(
                DescribeId.Create("booth-vraciu-conjecture-3-7-refuted"),
                DeclarationHandle.Create(
                    "D5/S0/Certificates/Polynomials/BoothVraciuDeterminant/Refutation.result"),
                H("Conjecture 3.7 is false"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "At each of the integers 0 through 83, the rational polynomial evaluation "
                            + "equals the cast of an integer determinant. Reducing those integer "
                            + "matrices modulo 1000003 preserves their determinants. Row swaps and "
                            + "lower and upper triangular factors certify all 84 reduced determinants. "
                            + "Their signed binomial sum is 375536 modulo 1000003, so the rational "
                            + "83rd unit forward difference at zero is nonzero.")),
                    Paragraph(Text(
                        "The 83rd difference of a polynomial of degree at most 82 vanishes. The "
                            + "witness therefore gives degree at least 83. These evaluations concern the "
                            + "polynomial with ε fixed at zero. The exact degree and the other parity "
                            + "are outside the scope of the Lean result."))),
                DescribeRole.Theorem))));
}
