using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class Problem62AssemblyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/HoffmanLondon/Problem62Assembly.";
    private const string ProblemSlug = "galvin-et-al-hoffman-london-problem-6-2";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/galvin2026hoffmanlondon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single finite target gives a strict order-seven violation and path minimization at every order from 115 onward.",
        H("An eventually Hoffman–London target"),
        Blocks(
            Paragraph(Text("Let t = 39908 and M = 5t⁷. The target H is the disjoint union of M copies of B and a blowup of the four-vertex path. Each path vertex is replaced by an independent set of t vertices, with all edges between adjacent fibers.")),
            Describe.Lean(DescribeId.Create("hoffman-london-b-card"),
                DeclarationHandle.Create(Module + "b_card"),
                H("The order of the branching tree"),
                StatementSource.FromAuthor(Disp(Compare(Call("card", F.Id("BVertex")),
                    FormulaRelationOperator.Equal, D(1, 9, 9, 5, 4)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The branching numbers 27, 9 and 81 give four depth classes of sizes 1, 27, 243 and 19683."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-eventual-target-count"),
                DeclarationHandle.Create(Module + "problem62Target_count"),
                H("Counting maps into the target"), StatementSource.FromAuthor(Disp(TargetCount())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a connected finite source, the two summands contribute M times the count into B and t raised to the source order times the count into the four-vertex path."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-eventual-seven-gap"),
                DeclarationHandle.Create(Module + "problem62Target_seven_gap"),
                H("The order-seven gap"), StatementSource.FromAuthor(Disp(SevenGap())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For B, the depth-class neighbor matrix has rows (0, 27, 0, 0), (1, 0, 9, 0), (0, 1, 0, 81) and (0, 0, 1, 0). For the four-vertex path, the endpoint and interior classes give rows (0, 1) and (1, 1). Apply each matrix to the all-ones vector to count rooted arms. The source path uses a single six-edge arm. The attached-leaf tree uses the product of the counts for arms of lengths two, three and one. Sum over root images with the corresponding class sizes.")),
                    Paragraph(Text("The two counts into B are 13953510522 for the path and 13953243708 for the attached-leaf tree. The counts into the four-vertex path are 68 and 72, respectively. The difference is 266814M − 4t⁷ = 1334066t⁷."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-eventual-seven-violation"),
                DeclarationHandle.Create(Module + "problem62Target_seven_violation"),
                H("The path fails to minimize at order seven"), StatementSource.FromAuthor(Disp(Compare(Count(F.Id("attachedLeaf")), FormulaRelationOperator.LessThan, Count(Path(D(7)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The competing tree attaches one leaf to the third vertex of the six-vertex path."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-eventual-path-minimization"),
                DeclarationHandle.Create(Module + "problem62Target_eventual"),
                H("The path minimizes at every order at least 115"), StatementSource.FromAuthor(Disp(Eventual(F.Id("problem62Target"), D(1, 1, 5)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A tree isomorphic to the path gives the same count. Every other tree has at least one extra map into the four-vertex path. Its blowup contribution exceeds all maps from the source path into the M copies of B, since M × 19954ⁿ < 39908ⁿ for n ≥ 115."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-problem-6-2"),
                DeclarationHandle.Create(Module + "problem62"),
                H("Galvin et al., Problem 6.2"), StatementSource.FromAuthor(Existential()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The witnesses are the target H above and the cutoffs alpha = 7 and beta = 115. Each tree of order n can be labeled by Fin n. Relabeling preserves the homomorphism count. The path belongs to that tree family at every order under consideration, so the universal lower bound states that the path attains the minimum.")),
                    Paragraph(Text("[Galvin, Marmorino, McMillon, Nir and Redlich, Problem 6.2, PDF p. 30](https://arxiv.org/pdf/2512.23828v1#page=30)"))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(ProblemSlug), ResolutionKind.Proved))
        )));

    private static Formula Existential()
    {
        var vertices = F.Id("V");
        var target = F.Id("H");
        var alpha = F.Id("alpha");
        var beta = F.Id("beta");
        var tree = F.Id("T");
        var nat = F.Id("Nat");

        var violation = Bind(FormulaQuantifier.Exists, "T", Call("SimpleGraph", Call("Fin", alpha)),
            And(Call("IsTree", tree), Compare(Call("homCount", tree, target),
                FormulaRelationOperator.LessThan, Call("homCount", Path(alpha), target))));
        var eventual = Eventual(target, beta);
        var bounds = And(Compare(alpha, FormulaRelationOperator.LessThan, beta), And(violation, eventual));

        return Disp(Bind(FormulaQuantifier.Exists, "V", F.Id("Type"),
            Bind(FormulaQuantifier.Exists, "h", Call("Finite", vertices),
                Bind(FormulaQuantifier.Exists, "H", Call("SimpleGraph", vertices),
                    Bind(FormulaQuantifier.Exists, "alpha", nat,
                        Bind(FormulaQuantifier.Exists, "beta", nat, bounds))))));
    }

    private static Formula TargetCount()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var copies = Multiply(F.Id("problem62Copies"), Call("homCount", g, F.Id("B")));
        var blowup = Multiply(new Formula.Power(F.Id("problem62Scale"), Call("card", v)),
            Call("homCount", g, Path(D(4))));
        var law = Compare(Count(g), FormulaRelationOperator.Equal,
            new Formula.Binary(copies, FormulaBinaryOperator.Add, blowup));
        return Bind(FormulaQuantifier.ForAll, "V", Seq(F.Id("Type"), Star),
            Seq(OpenBracket, Call("Finite", v), CloseBracket, Sp,
                Bind(FormulaQuantifier.ForAll, "G", Call("SimpleGraph", v),
                    Implies(Call("Connected", g), law))));
    }

    private static Formula SevenGap() =>
        Compare(Count(Path(D(7))), FormulaRelationOperator.Equal,
            new Formula.Binary(Count(F.Id("attachedLeaf")), FormulaBinaryOperator.Add,
                Multiply(D(1, 3, 3, 4, 0, 6, 6), new Formula.Power(F.Id("problem62Scale"), D(7)))));

    private static Formula Eventual(Formula target, Formula cutoff)
    {
        var order = F.Id("n");
        var tree = F.Id("T");
        return Bind(FormulaQuantifier.ForAll, "n", F.Id("Nat"),
            Implies(Compare(cutoff, FormulaRelationOperator.LessThanOrEqual, order),
                Bind(FormulaQuantifier.ForAll, "T", Call("SimpleGraph", Call("Fin", order)),
                    Implies(Call("IsTree", tree), Compare(Call("homCount", Path(order), target),
                        FormulaRelationOperator.LessThanOrEqual, Call("homCount", tree, target))))));
    }

    private static Formula Path(Formula order) => Call("pathGraph", order);

    private static Formula Count(Formula source) => Call("homCount", source, F.Id("problem62Target"));

    private static Formula Multiply(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);

    private static Formula Compare(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
}
