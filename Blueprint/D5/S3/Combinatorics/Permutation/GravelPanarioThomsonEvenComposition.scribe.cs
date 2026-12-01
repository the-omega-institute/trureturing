using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class GravelPanarioThomsonEvenCompositionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/GravelPanarioThomsonEvenComposition";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/gravel2019unicyclic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The prescribed residue composition in even dimension has multiple cycles.",
        H("Even-dimensional compositions of Gravel, Panario, and Thomson"),
        Blocks(
            Paragraph(Text(
                "Conjecture 1 in arXiv:1809.03551v3, §4.1, concerns the composition in equation (3). "
                + "For a monic irreducible binary modulus Q of degree n, the coefficient vector a "
                + "represents the class of Pₐ = ∑ᵢ aᵢXⁱ in the quotient by Q. "
                + "Round k returns the coefficients of the remainder of (Pₐ + Pᵦ) raised to "
                + "the power 2ⁿ − 2ᵏ − 1. Round zero acts first and b is fixed throughout.")),
            Describe.Lean(
                DescribeId.Create("even-composition"),
                DeclarationHandle.Create(Module + ".result"),
                H("Conjecture 1 on the coefficient vectors"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Here n is the natural degree of Q, Γₙ is the space of n binary coefficients, "
                        + "and σ is the composition for the given Q and b. The statement quantifies "
                        + "over every irreducible binary Q of even degree and every b, including zero. "
                        + "Irreducibility forces positive degree, and over the binary field it also "
                        + "forces monicity. The bijectivity clause makes the orbit assertion precisely "
                        + "the exclusion of a full cycle in Definition 1, P2.")),
                    Paragraph(Text(
                        "The canonical power basis identifies coefficient vectors with the quotient "
                        + "field of cardinality 2ⁿ. Writing β for the image of b, each quotient round "
                        + "is Fᵏ ∘ J ∘ Tᵦ, where F is squaring, J is inversion extended by zero, and Tᵦ "
                        + "adds β. The round exponent is positive for every k < n, so the identity "
                        + "holds at x + β = 0 as well. Conjugation by the coefficient bijection "
                        + "gives the specified composition and preserves its orbits.")),
                    Paragraph(Text(
                        "For n = 2h, applying the squaring relation of Remark 1 to adjacent "
                        + "rounds gives one factor of sign(F) per pair. Thus the composition has "
                        + "the sign of Fʰ. The map Fʰ is an involution and its nonzero fixed points "
                        + "are the kernel of the (2ʰ − 1)-st power map on the cyclic multiplicative "
                        + "group of order 2^(2h) − 1. Including zero gives "
                        + "2ʰ fixed points. If h ≥ 2 the number of transpositions "
                        + "2^(h − 1)(2ʰ − 1) is even, whereas a full cycle on 2ⁿ points is odd.")),
                    Paragraph(Text(
                        "For n = 2 the exponents are 2 and 1. The composition "
                        + "x ↦ (x + β)² + β fixes β, which suffices to exclude a full cycle."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), j = F.Id("j");
        Formula q = F.Id("Q"), n = F.Id("n");
        Formula vectors = new Formula.Subscript(Gamma, n);
        Formula orbit = new Formula.Apply(new Formula.Power(SigmaLower, j), [a]);
        Formula travels = Bind(FormulaQuantifier.Exists, "j", Seq(Mathbb, Grp(F.Id("N"))),
            Equal(orbit, c));
        Formula fullOrbit = Bind(FormulaQuantifier.Exists, "a", vectors,
            Bind(FormulaQuantifier.ForAll, "c", vectors, travels));
        Formula conclusion = Seq(Operatorname, Grp(F.Id("Bijective")), Open, SigmaLower, Close,
            Sp, Land, Sp, Neg, Open, fullOrbit, Close);
        Formula modulus = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(2)),
            OpenBracket, F.Id("X"), CloseBracket);
        Formula conditions = Seq(Operatorname, Grp(F.Id("Irreducible")), Open, q, Close,
            Sp, Land, Sp, Operatorname, Grp(F.Id("Even")), Open, n, Close);
        return Disp(Bind(FormulaQuantifier.ForAll, "Q", modulus, Seq(
            conditions, Sp, Implies, Sp, Bind(FormulaQuantifier.ForAll, "b", vectors, conclusion))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
}
