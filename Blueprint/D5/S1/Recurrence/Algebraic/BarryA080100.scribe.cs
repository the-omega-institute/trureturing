using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic;

internal sealed class BarryA080100Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/BarryA080100.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barry2026sprugnolihalves");

    private static readonly Formula N = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula n = F.Id("n");
    private static readonly Formula k = F.Id("k");
    private static readonly Formula x = F.Id("x");
    private static readonly Formula g = F.Id("g");
    private static readonly Formula f1 = new Formula.Subscript(F.Id("f"), D(1));
    private static readonly Formula f2 = new Formula.Subscript(F.Id("f"), D(2));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Barry's two printed arrays give A080100 by summing entry residues modulo two.",
        H("Barry's A080100 conjecture for the Sprugnoli vertical half"),
        Blocks(
            Paragraph(Text("Section 6 of Barry's arXiv:2612.09989v1 gives a vertical-half formula on "
                + "p. 11 and a Sprugnoli triple on p. 12. The triple uses the coefficient convention "
                + "in §2, p. 3. With C the integer Catalan series, the factors are "
                + "g(x) = 1/(1 − 4x²), f₂(x) = xC(x²), and f₁(x) = x(1 + f₂(x)). "
                + "At row 2 and column 0 the vertical half gives 2 and the triple gives 4. "
                + "Their least nonnegative residues agree in every position 0 ≤ k ≤ n.")),
            Paragraph(Text("Barry's arXiv:2005.04066v2, §9, p. 31, identifies A080100 as the "
                + "row sums of the Rueppel Riordan triangle (1, xr(x)) after entrywise "
                + "reduction modulo two. The earlier OEIS A080100 entries give the same "
                + "parity sum as Σ_{k=0}^n (binom(n+k,k) mod 2) (Benoit Cloitre, 2004) "
                + "and Σ_{k=0}^n (binom(2n−k,n) mod 2) (Paul Barry, 2004).")),
            Node("printed-entry", "Entry from the stated Sprugnoli triple", "printedEntry",
                All(Seq(n, Comma, k), Equal(Call("printedEntry", n, k),
                    Call("coeff", n, Multiply(Multiply(g, Pow(f1, Mod2(k))),
                        Pow(Par(Multiply(x, f2)), Half(k)))))),
                "The column product is in ℤ[[x]], and its coefficient is in ℤ. "
                + "The operation coeff(n,S) extracts the coefficient of degree n from S.",
                DescribeRole.Definition),
            Node("vertical-entry", "Entry of the vertical half", "verticalEntry",
                All(Seq(n, Comma, k), Equal(Call("verticalEntry", n, k), VerticalEntry())),
                "This is the first binomial product displayed on p. 11. The product of "
                + "natural binomial coefficients is cast to ℤ. Index subtraction is natural "
                + "subtraction, and the source uses the formula on 0 ≤ k ≤ n.",
                DescribeRole.Definition),
            Node("printed-row", "Sum of residues for the stated triple", "printedRow",
                All(n, Equal(Call("printedRow", n), Row("printedEntry"))),
                "Each integer remainder modulo two is 0 or 1. The remainders are added in ℕ.",
                DescribeRole.Definition),
            Node("vertical-row", "Sum of residues for the vertical half", "verticalRow",
                All(n, Equal(Call("verticalRow", n), Row("verticalEntry"))),
                "The same integer remainder and natural-number sum are used for the vertical half.",
                DescribeRole.Definition),
            Node("result", "The A080100 identity for both arrays", "result", Result(),
                "Put U = xC(x) over the field with two elements. The Catalan equation gives "
                + "U = x + U², and squaring substitutes x² for x. Thus g reduces to 1, f₁ to U, "
                + "and xf₂ to U². The even and odd row sections of U raised to 2j are U raised "
                + "to j and zero. Those of U raised to 2j+1 are U raised to j+1 and U raised to j. "
                + "Lucas's theorem gives the same four cases for the parity of binom(2n−k,n), "
                + "so induction on n proves the in-range coefficient identity. One step of "
                + "Lucas's theorem identifies this parity with the vertical-half product. "
                + "Summing the sections gives S(0) = 1, S(2r) = 2S(r) for r > 0, and "
                + "S(2r+1) = S(r). In the even case the column-zero residue vanishes for r > 0. "
                + "Here z(n) counts zeros in the binary digits without leading zeros. "
                + "The digit list at n = 0 is empty. Its zero count and the rules for appending "
                + "a binary digit give the claimed identity by strong induction.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("barry-2026-sprugnoli-a080100-row-sums"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string title, string name, Formula formula,
        string prose, DescribeRole role, AssessedProvenance? provenance = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance ?? AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(Formula name, Formula body) =>
        Seq(Forall, Sp, name, Colon, Sp, N, Comma, Sp, body);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Mod2(Formula value) => Call("mod", value, D(2));
    private static Formula Half(Formula value) => new Formula.Floor(new Formula.Fraction(value, D(2)));

    private static Formula VerticalEntry()
    {
        var index = Subtract(Multiply(D(2), n), k);
        return Call("intCast", Multiply(Call("binom", Mod2(index), Mod2(n)),
            Call("binom", Half(index), Half(n))));
    }

    private static Formula Row(string entry) =>
        Seq(new Formula.Subscript(Sum, Seq(D(0), Sp, Le, Sp, k, Sp, Le, Sp, n)),
            Sp, Call("toNat", Mod2(Call(entry, n, k))));

    private static Formula Result()
    {
        var expected = Pow(D(2), Call("z", n));
        return All(n, Seq(Par(Equal(Call("printedRow", n), expected)), Sp, Land, Sp,
            Par(Equal(Call("verticalRow", n), expected))));
    }
}
