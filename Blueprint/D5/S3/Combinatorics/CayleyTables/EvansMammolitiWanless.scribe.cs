using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CayleyTables;

internal sealed class EvansMammolitiWanlessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/CayleyTables/EvansMammolitiWanless.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/evansmammolitiwanless2021latin");
    private static readonly LibraryNoteRef Expansion =
        LibraryNoteRef.Create("D5/L/FiniteGroups/hamidoune2008isoperimetric");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite dense rectangle extends to a Latin subsquare of the same group table on its original symbols.",
        H("Evans–Mammoliti–Wanless Conjecture 4.1"),
        Blocks(
            Describe.Lean(DescribeId.Create("evans-mammoliti-wanless-latin-slices"),
                DeclarationHandle.Create(Module + "IsCayleySubsquare"), H("Latin subsquare slices"),
                StatementSource.FromAuthor(Disp(SubsquareDefinition())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The row at r has entries rc for c in C, and the column at c has entries rc for r in R. The slice equalities give existence for each symbol in each slice. Left and right cancellation give uniqueness. Thus the witness uses the original cells and exactly the original symbol set."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("evans-mammoliti-wanless-conjecture-4-1"),
                DeclarationHandle.Create(Module + "conjecture_4_1"), H("Extension at both strict thresholds"),
                StatementSource.FromAuthor(Disp(Result())),
                AssessedProvenance.FromRepo(Source, Expansion),
                Blocks(
                    Paragraph(Text("Conjecture 4.1, printed page 9. “Let L be a Cayley table of a group G. Suppose that R is an αm × βm submatrix of L containing m symbols, where α > ½ and β > ⅔. Then R is contained in an m × m subsquare of L.”")),
                    Paragraph(Text("The cardinality of the pointwise product XY counts distinct symbols. The strict inequalities force both finite index sets and their product to be nonempty. Group G may be infinite.")),
                    Paragraph(Text("Row and column intersections identify the two difference sets. The majority-overlap argument, as in Tao’s self-product case, turns their common carrier into a finite subgroup. Counting the fibers of the difference map shows that the column set is more than half the size of that subgroup.")),
                    Paragraph(Text("After normalization into the subgroup, a missing symbol gives a complementary product disjoint from the normalized columns. In an occupied coset, the finite generating-set expansion bound would contradict the size bound on this complementary product unless the coset were full. The full cosets give a divisibility contradiction. The expansion proof uses the minimization underlying Hamidoune’s Corollary 6.3, which credits Olson.")),
                    Paragraph(Text("Undoing normalization gives row and column cosets. Each row and column runs through the symbol coset by multiplication in the subgroup. With both thresholds strict the conclusion also includes a one-cell rectangle. In the additive group of integers, the source’s equality examples specialize to row and column pairs {0}, {0,1} and {0,1}, {-1,0}, with two and three symbols respectively."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("evans-mammoliti-wanless-2021-cayley-subsquares"),
                    ResolutionKind.Proved)))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula V(string name) => F.Id(name);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Ambient(Formula body) => All("G", V("Type"),
        Seq(OpenBracket, Call("Group", V("G")), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", V("G")), CloseBracket, Sp, Parenthesized(body)));
    private static Formula Finsets => Call("Finset", V("G"));
    private static Formula Card(Formula a) => Seq(Bar, a, Bar);
    private static Formula FinsetProduct(Formula x, Formula y) => Seq(x, Sp, Cdot, Sp, y);
    private static Formula Singleton(Formula a) => Seq(OpenBrace, a, CloseBrace);
    private static Formula In(Formula x, Formula y) => Seq(x, Sp, InMacro, Sp, y);
    private static Formula Included(Formula x, Formula y) => Seq(x, Sp, Subseteq, Sp, y);
    private static Formula Less(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.LessThan, y);
    private static Formula And(Formula x, Formula y) =>
        new Formula.Logic(Parenthesized(x), FormulaLogicOperator.And, Parenthesized(y));
    private static Formula Implies(Formula x, Formula y) =>
        new Formula.Logic(Parenthesized(x), FormulaLogicOperator.Implies, Parenthesized(y));

    private static Formula SubsquareDefinition()
    {
        var r = V("r"); var c = V("c"); var rows = V("R"); var cols = V("C"); var symbols = V("S");
        var slices = And(All("r", V("G"), Implies(In(r, rows), Equal(FinsetProduct(Singleton(r), cols), symbols))),
            All("c", V("G"), Implies(In(c, cols), Equal(FinsetProduct(rows, Singleton(c)), symbols))));
        return Ambient(All("R", Finsets, All("C", Finsets, All("S", Finsets,
            new Formula.Logic(Call("IsCayleySubsquare", rows, cols, symbols), FormulaLogicOperator.Iff,
                Parenthesized(slices))))));
    }

    private static Formula Result()
    {
        var x = V("X"); var y = V("Y"); var rows = V("R"); var cols = V("C");
        var symbols = FinsetProduct(x, y);
        var witness = Exists("R", Finsets, Exists("C", Finsets, And(Included(x, rows),
            And(Included(y, cols), And(Equal(Card(rows), Card(symbols)),
                And(Equal(Card(cols), Card(symbols)), Call("IsCayleySubsquare", rows, cols, symbols)))))));
        return Ambient(All("X", Finsets, All("Y", Finsets,
            Implies(Less(Card(symbols), Multiply(D(2), Card(x))),
                Implies(Less(Multiply(D(2), Card(symbols)), Multiply(D(3), Card(y))), witness)))));
    }
}
