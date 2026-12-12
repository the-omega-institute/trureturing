using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel;

internal sealed class BarryConjecture10Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/BarryConjecture10";
    private static readonly LibraryNoteRef Barry =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/barry2021generalizedrueppel");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The integer Hankel transform of the coefficients of 1−X/r(X²) has period four.",
        H("Barry's Conjecture 10"),
        Blocks(
            Describe.Lean(DescribeId.Create("barry-conjecture-10-rueppel-series"),
                DeclarationHandle.Create(Module + ".rueppel"), H("The Rueppel series"),
                StatementSource.FromAuthor(RueppelFormula()),
                AssessedProvenance.FromLiterature(Barry),
                Blocks(Paragraph(Text("The series belongs to the ring of integer formal power series. "
                    + "Its constant coefficient is one, so its reciprocal exists in that ring. "
                    + "The exponent at k=0 is zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("barry-conjecture-10-all-index-result"),
                DeclarationHandle.Create(Module + ".barry_conjecture_10"),
                H("The all-index Hankel determinant"),
                StatementSource.FromAuthor(DeterminantFormula()),
                AssessedProvenance.FromLiterature(Barry),
                Blocks(
                    Paragraph(Text("The matrix has n+1 rows and columns, with both indices running "
                        + "from zero to n. Coefficients are taken in the formal series 1−X/r(X²). "
                        + "Substituting X² in the reciprocal of r gives the reciprocal of r(X²), "
                        + "since substitution preserves multiplication and one.")),
                    Paragraph(Text("Write Hₘˢ(g) for the size-m matrix with entries "
                        + "given by coefficient i+j+s of g. Let b=1/r. Congruence by the lower "
                        + "unit triangular Toeplitz matrix of r turns Hₘ¹(b) into −Hₘ¹(r). "
                        + "For size m+1 at shift zero the same congruence gives the diagonal blocks "
                        + "1 and −Hₘ²(r). The Toeplitz determinant is one, so these congruences "
                        + "give signed identities for the reciprocal determinants.")),
                    Paragraph(Text("The Rueppel coefficients at odd indices reproduce the original "
                        + "sequence, and the only nonzero coefficient at an even index is the "
                        + "constant term. Parity reordering and induction give squared determinants "
                        + "one at shifts zero and one. At shift two the diagonal parity blocks vanish. "
                        + "Equal parity block sizes give squared determinant one, and unequal sizes "
                        + "give zero. The empty determinant is one. For the signed shift-two "
                        + "evaluation, Cigler (arXiv:1803.05164v2, §3.2, equation (3.6) and "
                        + "the formula following it, pp. 19–20) gives d(2k,2)=(−1)ᵏ and "
                        + "d(2k+1,2)=0, where the first argument is the matrix size. "
                        + "The proof uses the square of this evaluation.")),
                    Paragraph(Text("The parity reindexings come from SunA006077Binary. "
                        + "The equal-sized cross blocks use SunA006077.cross_block_det. "
                        + "Taking A=0 and B=C=I in this identity gives the sign of the block swap.")),
                    Paragraph(Text("For the target series, index zero has coefficient one, positive "
                        + "even indices have coefficient zero, and coefficient 2j+1 is −bⱼ. "
                        + "Parity reordering and the reciprocal identities give h₂ₖ=(−1)ᵏ. "
                        + "For h₂ₖ₊₁, the determinant is −1 when k is even and zero when k is odd. "
                        + "These cases give the four residues in the statement, including h₀=1."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("barry-2021-rueppel-hankel-conjecture-10"),
                    ResolutionKind.Proved)))));

    private static Formula RueppelFormula()
    {
        var x = F.Id("X");
        var k = F.Id("k");
        return Disp(Seq(Call("r", x), Sp, Eq, Sp, Sum, Underscore, Grp(k, Eq, D(0)),
            Caret, Grp(Infty), Sp, Pow(x, Seq(Pow(D(2), k), Minus, D(1)))));
    }

    private static Formula DeterminantFormula()
    {
        var x = F.Id("X");
        var n = F.Id("n");
        var index = Seq(F.Id("i"), Plus, F.Id("j"));
        var g = Seq(D(1), Minus, new Formula.Fraction(x, Call("r", Pow(x, D(2)))));
        var entry = Seq(OpenBracket, Pow(x, index), CloseBracket, Sp, Open, g, Close);
        var matrix = Seq(Left, OpenBracket, entry, Right, CloseBracket,
            Underscore, Grp(D(0), Sp, Le, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Le, Sp, n));
        return Disp(Seq(Forall, Sp, n, InMacro, Mathbb, Grp(F.Id("N")), Comma, Quad,
            Call("det", matrix), Sp, Eq, Sp, Begin, Grp(F.Id("cases")),
            D(1), Amp, Congruent(n, 0), RowBreak,
            Minus, D(1), Amp, Congruent(n, 1), Sp, Lor, Sp, Congruent(n, 2), RowBreak,
            D(0), Amp, Congruent(n, 3), End, Grp(F.Id("cases"))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Pow(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Congruent(Formula value, byte residue) =>
        Seq(value, Sp, Equiv, Sp, D(residue), Sp, Pmod, Grp(D(4)));
}
