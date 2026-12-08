using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ComponentPacking;

internal sealed class HausmannQuestion53RefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion53Refutation";
    private const string Supplier = "D5/S3/Combinatorics/Graph/ComponentPacking/HausmannQuestion54Refutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/hausmann2026weightedmaxcut");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Seven pentagons of GP(7,2) refute the nonempty-parts and residual-bipartite readings of Hausmann Question 5.3.",
        H("A pentagon obstruction to Hausmann Question 5.3"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hausmann53-claim"),
                DeclarationHandle.Create(Owner + ".claim"),
                H("The partition assertion under either scope condition"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Question 5.3 in Section 5 of Will Hausmann's Weighted Max Cut in Subcubic Graphs asks for a partition of each finite triangle-free subcubic simple graph. The independent side L and the residual side R are disjoint and cover all vertices. For each connected component C of the induced graph on R and each vertex v in L, the graph induced by the vertices of C together with v must admit a two-coloring. https://arxiv.org/pdf/2611.05178v1#page=13")),
                    Paragraph(Text("The displayed claim permits either two nonempty parts or a two-colorable induced graph on R, with the choice made for each input graph. The second branch allows empty parts and expresses the extra residual condition from the structural premise of Theorem 2.2. The local condition alone holds vacuously when L is empty and R is the whole vertex set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hausmann53-result"),
                DeclarationHandle.Create(Owner + ".result"),
                H("One graph rules out both scope conditions"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the labelled GP(7,2) on Fin 14 from HausmannQuestion54Refutation.counterGraph with its decidable adjacency. HausmannQuestion54Refutation.legal gives degree at most three and odd girth five. A triangle would yield a simple odd cycle of length three.")),
                    Paragraph(Text("Write u_i = i and v_i = 7 + i, with subscripts taken modulo seven. For each i, the sequence u_i, u_(i+1), u_(i+2), v_(i+2), v_i closes to a pentagon. A pentagon meeting L at just one vertex has its other four vertices in one residual component. Adjoining that vertex restores an odd cycle. A pentagon missing L lies in one residual component. It violates the local test upon adjoining any vertex of a nonempty L, and it violates residual two-colorability directly when that condition is imposed.")),
                    Paragraph(Text("Independence permits at most two vertices from L in a pentagon, so each of the seven pentagons must contain exactly two. Each outer vertex occurs three times and each inner vertex twice. If a and b count the vertices of L in the two layers, then 3a + 2b = 14. Each layer is a seven-cycle, so a and b are at most three. The equality forces a to be even and hence at most two, which gives 3a + 2b at most twelve.")),
                    Paragraph(Text("Thus a single triangle-free subcubic graph excludes both readings. The weighted four-fifths inequality remains a separate question."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hausmann-2026-question-5-3-refutation"),
                    ResolutionKind.Refuted))),
        [DocumentEdge.Dependency.Create(GidRef.Create(Supplier))]));

    private static Formula ClaimFormula()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var left = F.Id("L");
        var right = F.Id("R");
        var vertex = F.Id("v");
        var component = F.Id("C");
        var clique = F.Id("S");

        var subcubic = All("v", vertices, new Formula.Relation(
            Call("degree", graph, vertex), FormulaRelationOperator.LessThanOrEqual, D(3)));
        var triangleFree = new Formula.Not(Bind(FormulaQuantifier.Exists, "S",
            Call("Finset", vertices), Call("IsNClique", graph, D(3), clique)));

        var residual = Call("induce", graph, right);
        var support = Call("image", F.Id("SubtypeVal"), Call("supp", component));
        var augmented = Call("induce", graph, Call("union", support, Call("singleton", vertex)));
        var membership = new Formula.Relation(vertex, FormulaRelationOperator.MemberOf, left);
        var local = All("C", Call("ConnectedComponent", residual),
            All("v", vertices, Implies(membership, Call("Colorable", augmented, D(2)))));
        var scope = new Formula.Logic(
            And(Call("Nonempty", left), Call("Nonempty", right)),
            FormulaLogicOperator.Or, Call("Colorable", residual, D(2)));
        var partition = And(Call("Disjoint", left, right),
            And(new Formula.Relation(Call("union", left, right),
                FormulaRelationOperator.Equal, Call("univ", vertices)),
                And(Call("IsIndepSet", graph, left), And(scope, local))));
        var conclusion = Bind(FormulaQuantifier.Exists, "L", Call("Set", vertices),
            Bind(FormulaQuantifier.Exists, "R", Call("Set", vertices), partition));

        var assertion = All("V", F.Id("Type"),
            Seq(OpenBracket, Call("Fintype", vertices), CloseBracket,
                OpenBracket, Call("DecidableEq", vertices), CloseBracket,
                All("G", Call("SimpleGraph", vertices),
                    Seq(OpenBracket, Call("DecidableRel", Call("Adj", graph)), CloseBracket,
                        Implies(subcubic, Implies(triangleFree, conclusion))))));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, assertion));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string variable, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(variable), domain, body);

    private static Formula All(string variable, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, variable, domain, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
