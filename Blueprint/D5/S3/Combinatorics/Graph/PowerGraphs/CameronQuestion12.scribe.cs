using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CameronQuestion12Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/cameron2021graphsdefinedongroups");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An induced four-cycle refutes Cameron's Question 12 about cograph power graphs.",
        H("Cameron's Question 12 on cograph power graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("cameron-power-graph"),
                DeclarationHandle.Create(Prefix + "powerGraph"), H("The power graph"),
                StatementSource.FromAuthor(Disp(new Formula.Relation(
                    Call("Pow", V("G")), FormulaRelationOperator.Equal, Call("powerGraph", V("G"))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The vertex set consists of all the elements of a group G. Distinct elements a and b are adjacent if a raised to an integer power equals b or b raised to an integer power equals a. For finite groups this agrees with the positive-power convention, since any exponent can be replaced by a positive representative modulo the element order."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cameron-question-12-claim"),
                DeclarationHandle.Create(Prefix + "CameronQuestion12"), H("The embedding assertion at universe zero"),
                StatementSource.FromAuthor(Disp(new Formula.Relation(
                    Call("CameronQuestion12"), FormulaRelationOperator.Equal, Paren(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Question 12 asks whether every cograph occurs as an induced subgraph in the power graph of some finite group whose power graph is also a cograph. The designated claim places both carriers in Type 0. Every finite graph can be relabeled on Fin n, and every finite group can be transported to Fin m with its multiplication. Thus Type 0 includes representatives of all finite graphs and groups up to isomorphism. Cographs are induced four-vertex path free, and induced containment requires an injective map preserving and reflecting adjacency."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cameron-induced-cycle-obstruction"),
                DeclarationHandle.Create(Prefix + "induced_path_of_induced_cycle"), H("Induced four-cycles force induced paths"),
                StatementSource.FromAuthor(Disp(Obstruction())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite group in any carrier universe, an induced four-cycle in its power graph forces an induced four-vertex path in the same power graph. The host graph need only be the full power graph of a finite group."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cameron-question-12-refutation"),
                DeclarationHandle.Create(Prefix + "cameron_question12_false"), H("Refutation by the four-cycle"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Paren(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The four-cycle on Fin 4 is a cograph. It already refutes the assertion with both carriers in Type 0. The internal proof lifts the same four-cycle to any source universe and allows an independent target universe. In an induced four-cycle in a finite power graph, the generated cyclic subgroups are comparable along its sides and incomparable across its diagonals. The inclusions alternate strictly, giving two incomparable top subgroups X and Y above the two incomparable bottom subgroups.")),
                    Paragraph(Text("The cyclic intersection K of X and Y has at least two distinct prime divisors by the incomparability of its two bottom subgroups. Choose a prime p whose exponent in the order of X exceeds its exponent in the order of K. Let P be the subgroup of X of full p-primary order and let Q be the subgroup of K of order q for a prime q distinct from p.")),
                    Paragraph(Text("Generators of P, X, Q, Y in that order form an induced four-vertex path. The three consecutive pairs are strictly comparable. P and Q are incomparable by their distinct prime divisors, P is not contained in Y since it is not contained in K, Y is not contained in P since it contains Q, and X and Y are incomparable. The induced path contradicts the cograph condition."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cameron-question-12-cograph-power-graph"),
                    ResolutionKind.Refuted)))));

    private static Formula V(string name) => StrataLint.Scribe.FormulaDsl.Id(name);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? Seq(Operatorname, Grp(V(name))) :
            new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Quantify(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Obstruction()
    {
        Formula powerGraph = Call("Pow", V("G"));
        Formula cycle = Call("IndContained", Call("Cycle", Num(4)), powerGraph);
        Formula path = Call("IndContained", Call("Path", Num(4)), powerGraph);
        return Quantify(FormulaQuantifier.ForAll, "G", Call("FiniteGroup"),
            new Formula.Logic(cycle, FormulaLogicOperator.Implies, path));
    }

    private static Formula ClaimBody()
    {
        Formula vertices = V("V"), graph = V("Gamma"), group = V("G");
        Formula powerGraph = Call("Pow", group);
        Formula containment = new Formula.Logic(Call("Cograph", powerGraph), FormulaLogicOperator.And,
            Call("IndContained", graph, powerGraph));
        Formula witness = Quantify(FormulaQuantifier.Exists, "G", Call("FiniteGroup", Num(0)), Paren(containment));
        Formula assertion = new Formula.Logic(Call("Cograph", graph), FormulaLogicOperator.Implies, witness);
        return Quantify(FormulaQuantifier.ForAll, "V", Call("Type", Num(0)),
            Quantify(FormulaQuantifier.ForAll, "Gamma", Call("SimpleGraph", vertices), assertion));
    }
}
