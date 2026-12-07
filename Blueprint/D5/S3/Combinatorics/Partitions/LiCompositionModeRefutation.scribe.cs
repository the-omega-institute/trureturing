using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class LiCompositionModeRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Asymptotics/li2020asymptoticmultinomial");
    private static LibraryNoteRef Data => LibraryNoteRef.Create("D5/L/Asymptotics/hardin2010a180281");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three positive ordered parts of sum six refute Li's two proposed maximum positions.",
        H("Li's fixed-length composition mode"),
        Blocks(
            Entry("largest-part", "largestPart", "Largest part of a composition", LargestPartFormula(),
                "A composition of a natural number is an ordered list of positive parts with that sum. Folding maximum over the list gives its largest part, with zero for the empty list.",
                DescribeRole.Definition),
            Entry("count", "count", "Cardinality at an exact largest part", CountFormula(),
                "The cardinality fixes the length, total and largest part while retaining the order of the parts.",
                DescribeRole.Definition),
            Entry("claim", "claim", "The two-position maximum assertion",
                Equal(Typed(Local("claim"), Q("Prop")), ClaimBody()),
                "For every natural n greater than two, the assertion asks for a positive natural q maximizing the count of n-part compositions of 2n among all positive natural candidate maxima. The two allowed indices are the floor of the binary logarithm of n and its successor. This is the explicit c = 1 mode-location clause of Li's Conjecture 4, Journal of Integer Sequences 23 (2020), Article 20.1.3, p. 3, in the range stated in the abstract.",
                DescribeRole.Definition),
            Entry("result", "result", "The two-position maximum assertion is false",
                new Formula.Not(Seq(Open, ClaimBody(), Close)),
                "At length zero the bounded count is one at total zero and zero at every other total. For positive length, removing the first part a gives a bijection in each first-part class with tails of one fewer part and total reduced by a, keeping the same bound. Sum over the positive a allowed by both the total and the bound. Subtract consecutive bounded counts to obtain the exact counts at each positive largest part. At n = 3 the floor of the binary logarithm is 1, so the two permitted indices are 1 and 2. Their counts are 0 and 1, while the count at 3 is 6. Taking r = 3 contradicts the maximum inequality in both cases and refutes the mode-location clause for n > 2. Weak unimodality remains a separate question.",
                DescribeRole.Theorem,
                "R. H. Hardin's 2010 OEIS A180281, with a formula credited to Robert Gerbicz, already tabulates the positive counts. Adding one to each box occupancy takes row n to ordered positive compositions of 2n into n parts and increases the maximum by one. The n = 3 row gives 1, 6 and 3 at largest parts 2, 3 and 4.")
        ), []));

    private static DocumentBlock Entry(string id, string name, string title, Formula formula, string prose,
        DescribeRole role, string? context = null) => Describe.Lean(
            DescribeId.Create("li-composition-" + id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)),
            role == DescribeRole.Theorem ? AssessedProvenance.FromRepo(Source, Data) : AssessedProvenance.FromLiterature(Source),
            context is null ? Blocks(Paragraph(Text(prose))) : Blocks(Paragraph(Text(prose)), Paragraph(Text(context))),
            role);

    private static Formula LargestPartFormula()
    {
        var composition = F.Id("composition");
        return All("total", N(), All("composition", At(Q("Composition"), F.Id("total")),
            Equal(At(Local("largestPart"), composition),
                At(Q("List", "foldr"), Q("max"), D(0), At(Q("Composition", "blocks"), composition)))));
    }

    private static Formula CountFormula()
    {
        var composition = F.Id("composition");
        return All("length", N(), All("total", N(), All("maximum", N(),
            Equal(At(Local("count"), F.Id("length"), F.Id("total"), F.Id("maximum")),
                At(Q("Nat", "card"), Seq(OpenBrace, Typed(composition, At(Q("Composition"), F.Id("total"))),
                    Sp, Mid, Sp, And(Equal(At(Q("Composition", "length"), composition), F.Id("length")),
                        Equal(At(Local("largestPart"), composition), F.Id("maximum"))), CloseBrace))))));
    }

    private static Formula ClaimBody()
    {
        var n = F.Id("n");
        var q = F.Id("q");
        var r = F.Id("r");
        var total = new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, n);
        var floorLog = At(Q("Nat", "log2"), n);
        var locations = new Formula.Logic(Equal(q, floorLog), FormulaLogicOperator.Or,
            Equal(q, new Formula.Binary(floorLog, FormulaBinaryOperator.Add, D(1))));
        var comparison = new Formula.Relation(At(Local("count"), n, total, r),
            FormulaRelationOperator.LessThanOrEqual, At(Local("count"), n, total, q));
        var maximal = All("r", N(), Imp(Lt(D(0), r), comparison));
        var witness = Seq(Exists, Sp, Typed(q, N()), Comma, Sp, And(Lt(D(0), q), And(locations, maximal)));
        return All("n", N(), Imp(Lt(D(2), n), witness));
    }

    private static Formula N() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Local(string name) => Q("D5", "S3", "Combinatorics", "Partitions", "LiCompositionModeRefutation", name);
    private static Formula Q(params string[] parts)
    {
        var items = new System.Collections.Generic.List<Formula>();
        foreach (var part in parts)
        {
            if (items.Count > 0) items.Add(Dot);
            items.Add(F.Id(part));
        }
        return Seq(Operatorname, Grp(Seq([.. items])));
    }
    private static Formula At(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Typed(Formula value, Formula type) => Seq(Open, value, Colon, Sp, type, Close);
    private static Formula All(string name, Formula type, Formula body) => Seq(Forall, Sp, Typed(F.Id(name), type), Comma, Sp, body);
    private static Formula Lt(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.TypeArrow(left, right);
}
