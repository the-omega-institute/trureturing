using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingCodeLawsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Pair(Formula first, Formula second) => Seq(Open, first, Comma, second, Close);

    private static Formula Fraction(Formula numerator, Formula denominator) =>
        Seq(Frac, Grp(numerator), Grp(denominator));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula N { get; } = F.Id("N");

    private static Formula K { get; } = F.Id("K");

    private static Formula S { get; } = F.Id("S");

    private static Formula T { get; } = F.Id("T");

    private static Formula A { get; } = F.Id("A");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula Fin(Formula size) => Seq(Op("Fin"), Sp, size);

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula Law(Formula family) => Subscript(Op("codeLaw"), family);

    private static Formula LawAt(Formula set) => Seq(Law(K), Open, set, Close);

    private static Formula Flip(Formula set) => Seq(Op("signFlip"), Open, set, Close);

    private static Formula FlipValue(Formula set) =>
        Seq(Subscript(Op("mixture"), Law(K)), Pair(D(1), Flip(set)));

    private static Formula CellsN { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula Families { get; } =
        Seq(Forall, Sp, K, Sp, Subseteq, Sp, Superscript(D(2), Fin(N)), Comma, Esc);

    private static Formula SymmDiff(Formula first, Formula second) =>
        Seq(Open, first, Sp, Setminus, Sp, second, Close, Sp, Cup, Sp, Open, second, Sp, Setminus, Sp, first, Close);

    private static Formula Closed { get; } =
        Seq(Open, Forall, Sp, S, Sp, InMacro, Sp, K, Comma, Sp, Forall, Sp, T, Sp, InMacro, Sp, K, Comma, Sp,
            SymmDiff(S, T), Sp, InMacro, Sp, K, Close);

    private static Formula ContainsEmpty { get; } = Seq(Emptyset, Sp, InMacro, Sp, K);

    private static Formula Cover { get; } =
        Seq(Forall, Sp, Cell, Sp, InMacro, Sp, Fin(N), Comma, Sp, Exists, Sp, S, Sp, InMacro, Sp, K, Comma, Sp,
            Cell, Sp, InMacro, Sp, S);

    private static Formula EvenMeet(Formula set) =>
        Seq(Op("Even"), Open,
            Card(Seq(OpenBrace, Cell, Sp, InMacro, Sp, S, Sp, Mid, Sp, Cell, Sp, InMacro, Sp, set, CloseBrace)),
            Close);

    private static Formula CodeSum { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, InMacro, Sp, K)), Sp, Superscript(D(4), Card(S)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The uniform law on a linear binary code has flip values 0 and 1, is a fair law exactly when the code "
        + "covers every cell, and has rank the sum of 4^|S| over the code.",
        H("Code laws: flip values, fairness and rank"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-code-laws-code-law"),
                DeclarationHandle.Create(Prefix + "codeLaw"),
                H("The code law of a family of sets of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    LawAt(S), Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    Fraction(D(1), Card(K)), Sp, Amp, Sp, S, Sp, InMacro, Sp, K, Comma, RowBreak,
                    D(0), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases")),
                    Comma, Quad, Sp, K, Sp, Subseteq, Sp, Superscript(D(2), Fin(N)), Comma, Sp,
                    S, Sp, Subseteq, Sp, Fin(N)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a family K of sets of N cells, the code law puts weight 1/|K| on each member of K "
                        + "and weight zero on every other set. For K empty all weights are zero. The weights "
                        + "are used as the weights c of the mixture mixture_c(x, y), the sum over all sets S "
                        + "of c(S) times the product of the overlaps inner(x_a, y_a) over the cells a of S.")),
                    Paragraph(Text(
                        "A linear binary code on N cells, viewed as a set of supports, is a family K that "
                        + "contains the empty set and is closed under symmetric difference; the symmetric "
                        + "difference (S minus T) union (T minus S) is the support of the sum of two code "
                        + "words over the field with two elements."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-code-laws-flip"),
                DeclarationHandle.Create(Prefix + "mixture_one_flip_codeLaw"),
                H("Flip values of a code law"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Families,
                    ContainsEmpty, Sp, Implies, Sp, Closed, Sp, Implies, Esc,
                    Forall, Sp, A, Sp, Subseteq, Sp, Fin(N), Comma, Sp,
                    FlipValue(A), Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")),
                    D(1), Sp, Amp, Sp, Forall, Sp, S, Sp, InMacro, Sp, K, Comma, Sp, EvenMeet(A), Comma, RowBreak,
                    D(0), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases"))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a linear code K the flip value of its code law at a set A, the sum over the "
                        + "members S of K of (-1)^|S cap A| divided by |K|, is 1 when every member meets A in "
                        + "an even number of cells and 0 otherwise. If some member S_0 meets A in an odd "
                        + "number of cells, the map sending S to the symmetric difference of S and S_0 is an "
                        + "involution of K that changes the sign (-1)^|S cap A|, so the signed sum is zero.")),
                    Paragraph(Text(
                        "Both hypotheses are needed; these examples are checked by hand and not part of the "
                        + "formal statement. For K empty the flip value is 0 at every A while the condition is "
                        + "vacuously true. For two cells and K = {empty set, {0}, {1}}, which is not closed, "
                        + "the flip value at {0} is (1 - 1 + 1)/3 = 1/3."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-laws-fair"),
                DeclarationHandle.Create(Prefix + "isFairLaw_codeLaw_iff"),
                H("A code law is fair exactly when the code covers every cell"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Families,
                    Closed, Sp, Implies, Sp,
                    Open, Op("IsFairLaw"), Open, Law(K), Close, Sp, Iff, Sp, Cover, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A fair law is a family of nonnegative weights in which, for every cell, the sets "
                        + "containing the cell and the sets missing it each carry total weight 1/2. For a "
                        + "family K closed under symmetric difference the code law is a fair law exactly when "
                        + "every cell lies in some member of K. The weights of the sets containing a cell a "
                        + "add up to (1 - f)/2 and those of the sets missing a to (1 + f)/2, where f is the "
                        + "flip value at {a}; when a lies in a member of K, K is nonempty, contains the empty "
                        + "set and f = 0 by the flip values above. Conversely, total weight 1/2 on the sets "
                        + "containing a forces one of them to be a member of K.")),
                    Paragraph(Text(
                        "The empty set need not be assumed: a nonempty closed family contains it, and for K "
                        + "empty both sides are false when N >= 1 and true when N = 0. Closure is needed, "
                        + "checked by hand and not part of the formal statement: for one cell, K = {{0}} "
                        + "covers the cell but puts weight 1 on the sets containing it."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-code-laws-rank"),
                DeclarationHandle.Create(Prefix + "rank_codeLaw"),
                H("Rank of a code law"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Families,
                    Subscript(Sum, Seq(S, Sp, Subseteq, Sp, Fin(N), Comma, Sp, D(0), Sp, Lt, Sp, LawAt(S))), Sp,
                    Superscript(D(4), Card(S)), Sp, Eq, Sp, CodeSum))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every family K the sets of positive weight under the code law are exactly the "
                        + "members of K, since 1/|K| > 0 whenever K has a member. So the rank of the code law, "
                        + "the sum of 4^|S| over the sets of positive weight, which is the least feature "
                        + "dimension of its mixture, is the sum of 4^|S| over the members of K. No hypothesis "
                        + "on K is needed.")),
                    Paragraph(Text(
                        "Examples, checked by hand and not part of the formal statement. Cells are numbered "
                        + "from 0 and each code is the set of all symmetric differences of its generators; "
                        + "each covers every cell, so its code law is a fair law with flip values 0 and 1. "
                        + "N = 1: generator {0}; 2 members; rank 5. "
                        + "N = 2: generator {0, 1}; 2 members; rank 17. "
                        + "N = 3: generators {0, 1}, {0, 2}; 4 members; rank 49. "
                        + "N = 4: generators {0, 1}, {0, 2, 3}; 4 members; rank 145. "
                        + "N = 5: generators {0, 1, 4}, {0, 2, 3}; 4 members; rank 385. "
                        + "N = 6: generators {0, 1, 2, 3}, {0, 1, 4, 5}; 4 members; rank 769. "
                        + "N = 7: generators {0, 2, 4, 6}, {1, 2, 5, 6}, {3, 4, 5, 6}; 8 members; rank 1793. "
                        + "N = 8: generators {0, 2, 4, 6, 7}, {1, 2, 5, 6, 7}, {3, 4, 5, 6, 7}; 8 members; "
                        + "rank 4865. "
                        + "Each of these ranks equals the lower bound 1 + 2^(N-1) rankFactor(N) of the page on "
                        + "the rank bound, so for one to eight cells that bound is the least feature dimension "
                        + "of a nonnegative marginal reading.")),
                    Paragraph(Text(
                        "Also checked by hand and not part of the formal statement: for N = 9 the bound "
                        + "1 + 2^8 * 44 = 11265 is not attained by any fair law with nonnegative flip values; "
                        + "an exact search found the least rank 12289. Whether the codes above are the only "
                        + "minimizers, up to renaming the cells, is not known here."))),
                DescribeRole.Theorem))));
}
