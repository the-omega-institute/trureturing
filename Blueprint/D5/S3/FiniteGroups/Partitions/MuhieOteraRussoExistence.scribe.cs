using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.Partitions;

internal sealed class MuhieOteraRussoExistenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/Partitions/MuhieOteraRussoExistence";
    private const string BreadthModule = "D5/S3/FiniteGroups/Partitions/MuhieOteraRussoBreadth";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/muhieoterarusso2025breadth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A simple finite group and a nonsimple finite group meet the global breadth bound, each without a nontrivial partition.",
        H("The existence clause of Conjecture 4.3"),
        Blocks(Describe.Lean(
            DescribeId.Create("mor-breadth-nonpartitioned-existence"),
            DeclarationHandle.Create(Module + ".exists_simple_and_nonsimple_nonpartitioned"),
            H("Simple and nonsimple groups without a nontrivial partition"),
            StatementSource.FromAuthor(Disp(And(
                Par(Witness("G", simple: true)), Par(Witness("K", simple: false))))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("The second sentence of Conjecture 4.3 asks for both kinds of group in the class defined by (1.7). "
                    + "Each existential binder supplies a carrier, its group structure and its finiteness proof.")),
                Paragraph(Text("The alternating group on seven points is simple and has order 2520. The 280 products of two "
                    + "disjoint 3-cycles give a global breadth of at least 93. Shared nonidentity powers force one member "
                    + "of a hypothetical partition to contain elements of orders 3, 4, 5 and 7. Its order is then divisible "
                    + "by 420, so its index is at most six. If it were proper, simplicity would make the coset action faithful, "
                    + "forcing 2520 to be at most six factorial.")),
                Paragraph(Text("The product of the quaternion group of order eight with the cyclic group of order two has order 16. "
                    + "The kernel of projection onto the quaternion factor is proper and nontrivial. Three generators share "
                    + "a nonidentity square, so partition uniqueness places all three in one member, forcing that member to be the whole group. "
                    + "There are four square roots and sixteen fourth roots of the identity. The fourth-root count attains "
                    + "global breadth four, and the breadth bound is 16 ≤ 20.")),
                Paragraph(Text("The first sentence of Conjecture 4.3, concerning all the families of Theorem 2.1, remains open here."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("muhie-otera-russo-2025-conjecture-4-3-existence"),
                ResolutionKind.Proved))),
        edges:
        [DocumentEdge.Dependency.Create(GidRef.Create(BreadthModule))]));

    private static Formula Witness(string name, bool simple)
    {
        var group = F.Id(name);
        var breadth = Call("B", group);
        var bound = new Formula.Relation(Call("card", group), FormulaRelationOperator.LessThanOrEqual,
            Seq(breadth, Sp, Cdot, Sp, Par(Seq(breadth, Sp, Plus, Sp, D(1)))));
        var simplicity = Call("IsSimpleGroup", group);
        var noPartition = Negate(Call("Nonempty", Call("NontrivialSubgroupPartition", group)));
        return Some(name, F.Id("Type"),
            Some("m", Call("Group", group),
                Some("f", Call("Finite", group),
                    And(simple ? simplicity : Negate(simplicity), And(noPartition, bound)))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula Par(Formula formula) => Seq(Open, formula, Close);
    private static Formula Negate(Formula formula) => Seq(Neg, Sp, formula);
    private static Formula And(Formula left, Formula right) => Seq(left, Sp, Land, Sp, right);
}
