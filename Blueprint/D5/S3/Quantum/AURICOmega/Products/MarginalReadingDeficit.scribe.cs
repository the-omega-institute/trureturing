using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Products;

internal sealed class MarginalReadingDeficitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit.";

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Superscript(Formula value, Formula index) =>
        Seq(value, Caret, Grp(index));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula N { get; } = F.Id("N");

    private static Formula K { get; } = F.Id("K");

    private static Formula Family { get; } = F.Id("F");

    private static Formula G { get; } = F.Id("G");

    private static Formula S { get; } = F.Id("S");

    private static Formula T { get; } = F.Id("T");

    private static Formula A { get; } = F.Id("A");

    private static Formula C { get; } = F.Id("c");

    private static Formula Cell { get; } = F.Id("a");

    private static Formula FinN { get; } = Seq(Op("Fin"), Sp, N);

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Value(Formula set) => Seq(C, Open, set, Close);

    private static Formula Card(Formula set) => Seq(Lvert, Sp, set, Sp, Rvert);

    private static Formula CellsN { get; } = Seq(Forall, Sp, N, Sp, InMacro, Sp, Naturals, Comma, Sp);

    private static Formula Weights { get; } =
        Seq(Forall, Sp, C, Colon, Superscript(D(2), FinN), Sp, To, Sp, Reals, Comma, Esc);

    private static Formula ForallSets(Formula set) => Seq(Forall, Sp, set, Sp, Subseteq, Sp, FinN, Comma, Sp);

    private static Formula ForallFamilies(Formula family) =>
        Seq(Forall, Sp, family, Sp, Subseteq, Sp, Superscript(D(2), FinN), Comma, Sp);

    private static Formula FlipsNonneg { get; } =
        Seq(Open, ForallSets(A), D(0), Sp, Le, Sp, Subscript(Op("mixture"), C),
            Open, D(1), Comma, Op("signFlip"), Open, A, Close, Close, Close);

    private static Formula SymmDiff(Formula first, Formula second) =>
        Seq(Open, first, Sp, Setminus, Sp, second, Close, Sp, Cup, Sp, Open, second, Sp, Setminus, Sp, first, Close);

    private static Formula Closed(Formula family) =>
        Seq(Open, Forall, Sp, S, Sp, InMacro, Sp, family, Comma, Sp, Forall, Sp, T, Sp, InMacro, Sp, family, Comma, Sp,
            SymmDiff(S, T), Sp, InMacro, Sp, family, Close);

    private static Formula SumOf(Formula family) => Seq(Op("symmDiffSum"), Open, family, Close);

    private static Formula Span { get; } = Seq(Op("codeSpan"), Open, Family, Close);

    private static Formula Deficit(Formula set) => Seq(Value(Emptyset), Sp, Minus, Sp, Value(set));

    private static Formula TotalDeficit { get; } =
        Seq(Subscript(Sum, Seq(S, Sp, InMacro, Sp, Family)), Sp, Open, Deficit(S), Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For weights c with nonnegative flip values, c(S) + c(T) <= c(empty set) + c(S symmetric difference T). "
        + "So the deficits c(empty set) - c(S) add up along symmetric differences, and if the deficits of a "
        + "family sum to less than c(empty set), every symmetric difference of its members has positive weight.",
        H("Deficits of weights with nonnegative flip values along a code span"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-pair"),
                DeclarationHandle.Create(Prefix + "add_le_empty_add_symmDiff"),
                H("The pair inequality"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Weights,
                    FlipsNonneg, Sp, Implies, Esc,
                    ForallSets(S), ForallSets(T),
                    Value(S), Sp, Plus, Sp, Value(T), Sp, Le, Sp,
                    Value(Emptyset), Sp, Plus, Sp, Value(SymmDiff(S, T))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c be real weights on the sets of N cells whose flip values mixture_c(1, signFlip(A)), "
                        + "the sums over S of c(S) (-1)^|S cap A|, are all nonnegative. Then the weights of two "
                        + "sets add up to at most the weight of the empty set plus the weight of their symmetric "
                        + "difference (S minus T) union (T minus S). In terms of the deficit c(empty set) - c(S), "
                        + "which is nonnegative by the page on weight bounds, the deficit of the symmetric "
                        + "difference is at most the sum of the two deficits.")),
                    Paragraph(Text(
                        "By inversion, 2^N times the difference of the two sides is the sum over A of "
                        + "(1 - (-1)^|S cap A|) (1 - (-1)^|T cap A|) times the flip value at A. Each of the first "
                        + "two factors is 0 or 2, so every term is nonnegative. Neither fairness nor "
                        + "nonnegativity of the weights is used.")),
                    Paragraph(Text(
                        "The flip values are needed; this example is checked by hand and not part of the formal "
                        + "statement. On two cells the weights 1/2 on {0} and on {1} and 0 elsewhere have flip "
                        + "value -1 at {0, 1}, and for S = {0}, T = {1} the inequality would read 1 <= 0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-symm-diff-sum"),
                DeclarationHandle.Create(Prefix + "symmDiffSum"),
                H("The symmetric difference of the members of a family"),
                StatementSource.FromAuthor(Disp(Seq(
                    SumOf(G), Sp, Eq, Sp,
                    OpenBrace, Cell, Sp, InMacro, Sp, FinN, Sp, Mid, Sp, Op("Odd"), Open,
                    Card(Seq(OpenBrace, S, Sp, InMacro, Sp, G, Sp, Mid, Sp, Cell, Sp, InMacro, Sp, S, CloseBrace)),
                    Close, CloseBrace,
                    Comma, Quad, Sp, G, Sp, Subseteq, Sp, Superscript(D(2), FinN)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a family G of sets of N cells this is the set of the cells that lie in an odd number "
                        + "of members of G. It is the symmetric difference of all members of G, taken in any "
                        + "order: for the empty family it is the empty set, and adding a new member S to G "
                        + "replaces it by its symmetric difference with S."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-symm-diff-sum-empty"),
                DeclarationHandle.Create(Prefix + "symmDiffSum_empty"),
                H("The empty family"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, SumOf(Emptyset), Sp, Eq, Sp, Emptyset))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "No cell lies in a member of the empty family, so the symmetric difference of its "
                        + "members is the empty set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-symm-diff-sum-insert"),
                DeclarationHandle.Create(Prefix + "symmDiffSum_insert"),
                H("Adding a member to a family"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, ForallFamilies(G), ForallSets(S), Esc,
                    Neg, Sp, Open, S, Sp, InMacro, Sp, G, Close, Sp, Implies, Sp,
                    SumOf(Seq(G, Sp, Cup, Sp, OpenBrace, S, CloseBrace)), Sp, Eq, Sp, SymmDiff(S, SumOf(G))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Adding a set S that is not yet a member of G changes, for the cells of S and for no "
                        + "other cell, whether the number of members containing the cell is odd. If S already "
                        + "lies in G, the family does not change and the formula fails for nonempty S."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-code-span"),
                DeclarationHandle.Create(Prefix + "codeSpan"),
                H("The code span of a family of sets of cells"),
                StatementSource.FromAuthor(Disp(Seq(
                    Span, Sp, Eq, Sp,
                    OpenBrace, SumOf(G), Sp, Mid, Sp, G, Sp, Subseteq, Sp, Family, CloseBrace,
                    Comma, Quad, Sp, Family, Sp, Subseteq, Sp, Superscript(D(2), FinN)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The code span of a family F consists of the symmetric differences of all subfamilies of F. "
                        + "It contains the empty set, from the empty subfamily, and every member of F. Viewed as "
                        + "supports of words over the field with two elements, it is the linear span of F."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-span-members"),
                DeclarationHandle.Create(Prefix + "mem_codeSpan"),
                H("The members of the code span"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, ForallFamilies(Family), ForallSets(T), Esc,
                    T, Sp, InMacro, Sp, Span, Sp, Iff, Sp,
                    Exists, Sp, G, Sp, Subseteq, Sp, Family, Comma, Sp, SumOf(G), Sp, Eq, Sp, T))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "This is the definition of the code span: a set of cells lies in it exactly when it "
                        + "is the symmetric difference of the members of some subfamily of F."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-span-empty-set"),
                DeclarationHandle.Create(Prefix + "empty_mem_codeSpan"),
                H("The empty set lies in every code span"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, ForallFamilies(Family), Emptyset, Sp, InMacro, Sp, Span))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The empty subfamily of F has the empty set as symmetric difference. This holds for F "
                        + "empty as well."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-span-contains"),
                DeclarationHandle.Create(Prefix + "subset_codeSpan"),
                H("The code span contains the family"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, ForallFamilies(Family), Family, Sp, Subseteq, Sp, Span))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A member S of F is the symmetric difference of the subfamily with the single member "
                        + "S."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-span-closed"),
                DeclarationHandle.Create(Prefix + "symmDiff_mem_codeSpan"),
                H("Code spans are closed under symmetric difference"),
                StatementSource.FromAuthor(Disp(Seq(CellsN, ForallFamilies(Family), Esc, Closed(Span)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The symmetric difference of two members of the code span of F lies in the code span of F. "
                        + "It is enough to treat one member S of F and one member g of the span, say the symmetric "
                        + "difference of a subfamily G: removing S from G if it is there, and adding it otherwise, "
                        + "gives a subfamily with symmetric difference S symmetric difference g. The general case "
                        + "follows by adding the members of a subfamily one at a time. With the empty set in it, "
                        + "the code span is a linear binary code."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-span-least"),
                DeclarationHandle.Create(Prefix + "codeSpan_subset"),
                H("The code span is the least linear code containing the family"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, ForallFamilies(Seq(Family, Comma, Sp, K)), Esc,
                    Emptyset, Sp, InMacro, Sp, K, Sp, Land, Sp, Closed(K), Sp, Land, Sp,
                    Family, Sp, Subseteq, Sp, K, Sp, Implies, Sp, Span, Sp, Subseteq, Sp, K))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Every family K that contains the empty set and the members of F and is closed under "
                        + "symmetric difference contains the code span of F, by induction on the subfamily. As the "
                        + "code span is itself such a family, it is the smallest one. The empty set has to be "
                        + "assumed only for F and K both empty: a nonempty K closed under symmetric difference "
                        + "contains it, since the symmetric difference of a set with itself is empty."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-sum-bound"),
                DeclarationHandle.Create(Prefix + "empty_sub_symmDiffSum_le"),
                H("The deficit of a symmetric difference of a family"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Weights,
                    FlipsNonneg, Sp, Implies, Esc,
                    ForallFamilies(G),
                    Deficit(SumOf(G)), Sp, Le, Sp,
                    Subscript(Sum, Seq(S, Sp, InMacro, Sp, G)), Sp, Open, Deficit(S), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If all flip values are nonnegative, the deficit of the symmetric difference of the "
                        + "members of G is at most the sum of their deficits. The pair inequality is applied "
                        + "once for each member added to G; for the empty family both sides are zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-span-bound"),
                DeclarationHandle.Create(Prefix + "empty_sub_le_of_mem_codeSpan"),
                H("Deficits in the code span are bounded by the total deficit"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Weights,
                    FlipsNonneg, Sp, Implies, Esc,
                    ForallFamilies(Family), Forall, Sp, T, Sp, InMacro, Sp, Span, Comma, Sp,
                    Deficit(T), Sp, Le, Sp, TotalDeficit))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If all flip values are nonnegative, every member of the code span of F has deficit at most "
                        + "the sum of the deficits c(empty set) - c(S) of the members S of F. The previous "
                        + "theorem bounds the deficit of the symmetric difference of a subfamily G by the sum "
                        + "over G, and the remaining members of F contribute nonnegative deficits."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-reading-deficit-span-positive"),
                DeclarationHandle.Create(Prefix + "pos_of_mem_codeSpan"),
                H("A small total deficit makes the whole code span positive"),
                StatementSource.FromAuthor(Disp(Seq(
                    CellsN, Weights,
                    FlipsNonneg, Sp, Implies, Esc,
                    ForallFamilies(Family), TotalDeficit, Sp, Lt, Sp, Value(Emptyset), Sp, Implies, Sp,
                    Forall, Sp, T, Sp, InMacro, Sp, Span, Comma, Sp, D(0), Sp, Lt, Sp, Value(T)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If all flip values are nonnegative and the deficits of the members of F sum to less than "
                        + "c(empty set), every member of the code span of F has positive weight, because its "
                        + "deficit is less than c(empty set) as well. When every member of F has the weight of "
                        + "the empty set and this weight is positive, the sum is zero and the whole linear code "
                        + "spanned by F has positive weight.")),
                    Paragraph(Text(
                        "The strict inequality is needed; this example is checked by hand and not part of the "
                        + "formal statement. On two cells the weights 1/2, 1/4, 1/4 and 0 on the empty set, {0}, "
                        + "{1} and {0, 1} have the flip values 1, 1/2, 1/2 and 0. The deficits of {0} and {1} sum "
                        + "to exactly 1/2, the weight of the empty set, and their symmetric difference {0, 1} has "
                        + "weight 0."))),
                DescribeRole.Theorem))));
}
