using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class BinaryTreeEnumeratorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal partition enumerators recover the order and cover markings of full binary rooted trees.",
        H("Partition enumerators distinguish marked full binary rooted trees"),
        Blocks(Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
            H("Reconstruction from every partition coefficient"),
            StatementSource.FromAuthor(Disp(Result())),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/GraphInvariants/avaldjenaboumcnamara2023quasisymmetric")),
            Blocks(
                Paragraph(Text("The predicate BinaryRooted requires a tree Hasse graph, a unique minimal vertex "
                    + "and zero or two upper covers at every vertex. The labels are bijections with the respective "
                    + "finite ordinals. The coefficient partitionCount counts assignments with the given value "
                    + "multiplicities that respect all covers and increase strictly across label descents.")),
                Paragraph(Text("Adjoining a first variable extracts a product with one factor per child. "
                    + "For a mixed root, complementing the marks lets the larger child be strict. Its enumerator "
                    + "then divides the actual leading coefficient once, whereas a proposed factorization into "
                    + "two positive-degree polynomials would make it divide that coefficient twice. "
                    + "Factorization on finite alphabets recovers the two marked children and induction glues "
                    + "their isomorphisms."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("aval-djenabou-mcnamara-2023-full-binary-trees"),
                ResolutionKind.Proved)))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, domain, body);
    private static Formula Ex(string name, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.Exists, name, domain, body);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);

    private static Formula Labels(string order) => Call("Equiv", V(order), Call("Fin", Call("card", V(order))));
    private static Formula ForOrders(Formula body) => All("P", V("Type"), All("Q", V("Type"),
        Seq(OpenBracket, Call("Fintype", V("P")), CloseBracket, Sp,
            OpenBracket, Call("Fintype", V("Q")), CloseBracket, Sp,
            OpenBracket, Call("PartialOrder", V("P")), CloseBracket, Sp,
            OpenBracket, Call("PartialOrder", V("Q")), CloseBracket, Sp, body)));

    private static Formula CoefficientsEqual() => All("m",
        Call("Finsupp", V("Nat"), V("Nat")),
        Equal(Call("partitionCount", V("omega"), V("m")), Call("partitionCount", V("eta"), V("m"))));

    private static Formula MarkedIsomorphism() => Ex("e", Call("OrderIso", V("P"), V("Q")),
        All("a", V("P"), All("b", V("P"), Implies(Call("CovBy", V("a"), V("b")),
            Iff(Lt(Call("omega", V("b")), Call("omega", V("a"))),
                Lt(Call("eta", Call("e", V("b"))), Call("eta", Call("e", V("a")))))))));

    private static Formula Result() => ForOrders(All("omega", Labels("P"), All("eta", Labels("Q"),
        Implies(Call("BinaryRooted", V("P")), Implies(Call("BinaryRooted", V("Q")),
            Implies(CoefficientsEqual(), MarkedIsomorphism()))))));
}
