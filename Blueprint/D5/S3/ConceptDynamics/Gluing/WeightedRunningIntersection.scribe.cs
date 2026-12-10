using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Gluing;

internal sealed class WeightedRunningIntersectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/atserias2023monoids");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted running-intersection gluing",
        H("Weighted running-intersection gluing"),
        Blocks(
            Paragraph(Text("K is an arbitrary additive commutative monoid. Var is an arbitrary attribute type and Value assigns an arbitrary type to each attribute. An assignment on X gives a value only at attributes in X. Table(X) is the finitely supported function from these original dependent assignments to K. For an inclusion h:X into Y, mu(h,R) is Finsupp.mapDomain of the original restriction map. All equalities are equalities of complete tables. No attribute-domain inhabitant or finite domain is assumed. These standalone constructions are universe-polymorphic. The paper assumes finite scopes and nontrivial positive commutative monoids; these constructions prove extensions to arbitrary scopes and the trivial monoid. The full four-way characterization uses Type-0 attributes and dependent domains and includes transportation in all natural matrix dimensions, including zero, whereas the paper states transportation for positive dimensions.")),
            Describe.Lean(DescribeId.Create("marginal-single"),
                DeclarationHandle.Create(Module + "marginal_single"),
                H("A singleton marginal"),
                StatementSource.FromAuthor(Disp(All("h", V("ScopeInclusion"), All("a", V("Assignment"), All("c", V("K"), Eq(Call("mu", V("h"), Call("single", V("a"), V("c"))), Call("single", Call("restrict", V("h"), V("a")), V("c")))))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every inclusion X into Y, assignment a on Y and coefficient c in K, the marginal of the singleton at a with coefficient c is the singleton at its restriction with the same coefficient. Zero coefficients and empty scopes are included."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-refl"),
                DeclarationHandle.Create(Module + "marginal_refl"),
                H("Identity restriction"),
                StatementSource.FromAuthor(Disp(All("R", Call("Table", V("X")), Eq(Call("mu", V("identity"), V("R")), V("R"))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every scope X and every table R on X, restriction along the identity leaves R unchanged."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marginal-comp"),
                DeclarationHandle.Create(Module + "marginal_comp"),
                H("Composition of complete marginals"),
                StatementSource.FromAuthor(Disp(All("hXY", V("XSubsetY"), All("hYZ", V("YSubsetZ"), All("R", Call("Table", V("Z")), Eq(Call("mu", V("hXY"), Call("mu", V("hYZ"), V("R"))), Call("mu", Call("compose", V("hXY"), V("hYZ")), V("R")))))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For all scopes X contained in Y contained in Z, both successive complete marginals of every table on Z equal its direct marginal on X. This is the original Finsupp composition law applied to assignment restriction."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("joint-overlap"),
                DeclarationHandle.Create(Module + "overlap"),
                H("A joint determines the overlap"),
                StatementSource.FromAuthor(Disp(All("R", Call("Table", V("X")), All("S", Call("Table", V("Y")), Imp(Call("Joint", V("R"), V("S")), Eq(Call("muOverlap", V("R")), Call("muOverlap", V("S")))))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every pair of tables on X and Y, existence of a table on their union with those two marginals implies equality of their full marginals on X intersect Y. This implication needs only the additive commutative monoid laws. Pairwise joint existence is the premise; overlap equality is its consequence."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("overlap-gluing"),
                DeclarationHandle.Create(Module + "overlap_gluing"),
                H("Transportation constructs a joint"),
                StatementSource.FromAuthor(Disp(All("hc", Call("Conical", V("K")), All("hr", Call("BinaryRefinement", V("K")), Call("OverlapGluing", V("K")))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every conical K with binary refinement, every attribute type Var, dependent domain family Value, scopes X and Y, and finitely supported tables R on X and S on Y, equality of their complete overlap marginals implies one table on X union Y with both exact marginals. Finite-fiber transportation is applied to the original support subtypes. The assignment union supplied by compatible_union_restrictions assembles the compatible cells, and the original matrix rows and columns give the two marginals. Empty supports and empty domains require no default value."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("running-intersection-gluing"),
                DeclarationHandle.Create(Module + "running_intersection_gluing"),
                H("One joint for the entire finite list"),
                StatementSource.FromAuthor(Disp(All("hg", Call("OverlapGluing", V("K")), Call("RunningIntersectionGluing", V("K"))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Assume overlap gluing for all attribute types, dependent domains and scopes over K. For every natural n, family S indexed by Fin n, and table R(i) on each S(i), suppose the family has the list running-intersection property and every pair R(i), R(j) has an actual joint on S(i) union S(j). Then one table on the union of all S(i) has marginal R(i) for every i. The list property says that each noninitial S(i) meets the union of earlier scopes inside one S(j) with j less than i. The induction uses that earlier pair joint to identify the exact separator marginals, glues the accumulated prefix table to R(i), and preserves all previous marginals by composition. An empty family uses zero; a nonempty family starts from its first table. Empty scopes retain arbitrary scalar mass. No scope finiteness or nontriviality of K is needed."))),
                DescribeRole.Theorem)
        )));

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(V(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula p, Formula q) => new Formula.Logic(p, FormulaLogicOperator.Implies, q);
    private static Formula Eq(Formula p, Formula q) => new Formula.Relation(p, FormulaRelationOperator.Equal, q);
}
