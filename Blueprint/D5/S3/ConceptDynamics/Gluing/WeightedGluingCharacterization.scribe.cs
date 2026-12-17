using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Gluing;

internal sealed class WeightedGluingCharacterizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ConceptDynamics/Gluing/WeightedGluingCharacterization.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/atserias2023monoids");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four-way weighted gluing characterization",
        H("The four-way weighted gluing characterization"),
        Blocks(
            Paragraph(Text("K is an arbitrary additive commutative monoid. Var is an arbitrary attribute type and Value assigns an arbitrary type to each attribute. An assignment on X gives a value only at attributes in X. Table(X) is the finitely supported function from these original dependent assignments to K. For an inclusion h:X into Y, mu(h,R) is Finsupp.mapDomain of the original restriction map. All equalities are equalities of complete tables. No attribute-domain inhabitant or finite domain is assumed. The full four-way theorem quantifies over attributes and dependent domains in Type 0; the standalone overlap and running-intersection constructions are universe-polymorphic.")),
            Describe.Lean(DescribeId.Create("path-transportation"),
                DeclarationHandle.Create(Module + "path_transportation"),
                H("The independent tagged path converse"),
                StatementSource.FromAuthor(Disp(All("hc", Call("Conical", V("K")), All("hp", Call("PathGluing", V("K")), Call("Transportation", V("K")))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every conical K, the path property quantifies over every dependent domain family on four distinct attributes A, B, C, D and every family of three finitely supported tables on AB, BC and CD. If every pair has a joint, it supplies one joint preserving all three. This implies that for all natural m and n, including zero, and all vectors b:Fin m to K and c:Fin n to K with equal totals, one matrix d has exactly those row and column sums. Put L=Fin m plus Fin n; A and D have domain L, while B and C have domain Bool. The AB relation uses (inl i,false) with b(i) and (inr j,true) with c(j); BC has the two diagonal tuples with the common total; CD uses (true,inl i) with b(i) and (false,inr j) with c(j). Explicit ABC and BCD joints and a crossed ABCD joint establish the three pairwise extensions without transportation. In the common joint Y, conicality eliminates forbidden projected fibers. The entries Y(inl i,false,false,inr j) have rows b and columns c, from that same Y. Zero vector coordinates, zero total and empty matrix dimensions are retained. The paper states transportation for positive dimensions; this construction also proves the zero-dimension cases."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-gluing-four-way"),
                DeclarationHandle.Create(Module + "weighted_gluing_four_way"),
                H("Four equivalent global properties"),
                StatementSource.FromAuthor(Disp(FourWay())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every additive commutative monoid K with conicality, the theorem gives Transportation(K) if and only if OverlapGluing(K), OverlapGluing(K) if and only if RunningIntersectionGluing(K), and RunningIntersectionGluing(K) if and only if PathGluing(K). Transportation quantifies over all natural finite dimensions, including zero, and every balanced pair of vectors with zero coordinates allowed. Within the full four-way theorem, OverlapGluing quantifies over all Type-0 attribute types and dependent domains, arbitrary scopes and finitely supported tables, with equality of full overlap marginals. RunningIntersectionGluing quantifies over every finite ordered family satisfying the list property and every pairwise jointly extendible family of tables, concluding existence of one joint with all local marginals. PathGluing is the literal AB, BC, CD path on four distinct attributes, with arbitrary dependent domains and pairwise joint existence. Transportation gives binary refinement, the original finite-fiber construction gives overlap gluing, finite induction gives the global property, and the independent tagged converse closes the cycle. Empty supports, domains, scopes and families are included. K need not be nontrivial, and the scopes need not be finite. This formalizes the four-way characterization of the cited Theorem 3 and proves extensions to arbitrary scopes, the trivial monoid and zero matrix dimensions. The paper assumes finite scopes and nontrivial positive commutative monoids, and states transportation for positive dimensions. No uniqueness or normalized-probability assumption is imposed."))),
                DescribeRole.Theorem)
        )));

    private static Formula FourWay()
    {
        var k = V("K");
        var t = Call("Transportation", k);
        var o = Call("OverlapGluing", k);
        var r = Call("RunningIntersectionGluing", k);
        var p = Call("PathGluing", k);
        Formula Iff(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Iff, y);
        Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
        return All("K", V("Type"), Imp(Call("AddCommMonoid", k),
            Imp(Call("Conical", k), And(Iff(t, o), And(Iff(o, r), Iff(r, p))))));
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(V(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula p, Formula q) => new Formula.Logic(p, FormulaLogicOperator.Implies, q);
}
