using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class HomCountsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connectedness determines the target summand along walks.",
        H("Homomorphisms into sums and blowups"),
        Blocks(
            Describe.Lean(DescribeId.Create("hoffman-london-hom-count-sum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_sum"),
                H("Disjoint target sums"), StatementSource.FromAuthor(Disp(SumCount())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The summand containing the image of one vertex contains the entire image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-hom-count-copies"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_copies"),
                H("Indexed copies"), StatementSource.FromAuthor(Disp(CopiesCount())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A map chooses one copy index and a homomorphism to the base graph."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-hom-count-blowup"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_blowup"),
                H("Independent blowups"), StatementSource.FromAuthor(Disp(BlowupCount())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Projection gives a base homomorphism. Each source vertex chooses its own copy of the projected vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-hom-count-le"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts.homCount_le"),
                H("Bound by all vertex maps"), StatementSource.FromAuthor(Disp(CountBound())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Forgetting adjacency is injective."))),
                DescribeRole.Theorem)
        )));

    private static readonly Formula U = F.Id("U");
    private static readonly Formula V = F.Id("V");
    private static readonly Formula W = F.Id("W");
    private static readonly Formula X = F.Id("X");
    private static readonly Formula G = F.Id("G");
    private static readonly Formula Target = F.Id("H");
    private static readonly Formula K = F.Id("K");
    private static readonly Formula Type = Seq(F.Id("Type"), Star);

    private static Formula SumCount() =>
        Scope(Binder("U", Type), Binder("V", Type), Binder("W", Type),
            Instance("Finite", U), Instance("Finite", V), Instance("Finite", W),
            Binder("G", Call("SimpleGraph", U)), Binder("H", Call("SimpleGraph", V)),
            Binder("K", Call("SimpleGraph", W)),
            Connected(Eq(Count(Call("graphSum", Target, K)),
                new Formula.Binary(Count(Target), FormulaBinaryOperator.Add, Count(K)))));

    private static Formula CopiesCount() =>
        Scope(Binder("U", Type), Binder("V", Type), Instance("Finite", U), Instance("Finite", V),
            Binder("G", Call("SimpleGraph", U)), Binder("H", Call("SimpleGraph", V)), Binder("X", Type),
            Connected(Eq(Count(Call("copies", Target, X)),
                new Formula.Binary(Call("card", X), FormulaBinaryOperator.Multiply, Count(Target)))));

    private static Formula BlowupCount() =>
        Scope(Binder("U", Type), Binder("V", Type), Instance("Finite", U),
            Binder("G", Call("SimpleGraph", U)), Binder("H", Call("SimpleGraph", V)), Binder("X", Type),
            Eq(Count(Call("blowup", Target, X)),
                new Formula.Binary(new Formula.Power(Call("card", X), Call("card", U)),
                    FormulaBinaryOperator.Multiply, Count(Target))));

    private static Formula CountBound() =>
        Scope(Binder("U", Type), Binder("V", Type), Instance("Finite", U), Instance("Finite", V),
            Binder("G", Call("SimpleGraph", U)), Binder("H", Call("SimpleGraph", V)),
            new Formula.Relation(Count(Target), FormulaRelationOperator.LessThanOrEqual,
                new Formula.Power(Call("card", V), Call("card", U))));

    private static Formula Count(Formula target) => Call("homCount", G, target);

    private static Formula Connected(Formula body) =>
        new Formula.Logic(Call("Connected", G), FormulaLogicOperator.Implies, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Scope(params Formula[] items) =>
        Seq(items.SelectMany((item, index) => index == 0 ? new[] { item } : new[] { Sp, item }).ToArray());

    private static Formula Binder(string name, Formula type) =>
        Seq(Open, F.Id(name), Colon, Sp, type, Close);

    private static Formula Instance(string name, Formula type) =>
        Seq(OpenBracket, Call(name, type), CloseBracket);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
