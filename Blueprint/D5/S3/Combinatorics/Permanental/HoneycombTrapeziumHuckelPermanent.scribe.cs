using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permanental;

internal sealed class HoneycombTrapeziumHuckelPermanentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/molinari2022graphene");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A honeycomb triangle or trapezium has equal Hückel permanent and determinant for arbitrary row weights.",
        H("Molinari’s Hückel permanent identity"),
        Blocks(
            Describe.Lean(DescribeId.Create("huckel-permanent-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture 3"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("“Conjecture 3. The permanent and the determinant of Hₙ(𝐱, 𝐲) coincide. "
                    + "The same is true for Hₖ,ₙ(𝐱, 𝐲).” Molinari, arXiv:2206.14428v2, section 6, page 10. "
                    + "The existing huckel gives the triangle at k = 0 and the trapezium for k at most n. "
                    + "Molinari introduces free row parameters on page 2. Both weight functions in the formal statement take values "
                    + "in any commutative ring, including the real and complex numbers. The statement includes the empty matrix "
                    + "when k exceeds n."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("huckel-permanent-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Equality of the permanent and determinant"), StatementSource.FromAuthor(Disp(F.Id("claim"))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two permutation sums agree term by term. A permutation supported by the integer matrix "
                    + "with all boundary weights one has sign one by the layer criterion after comparison with the row rotations. "
                    + "The finite site set supplies the row bound used in the cycle argument. Any unsupported permutation has a zero weighted entry and "
                    + "hence contributes zero to both sums. No division or cancellation of weights is needed."))), DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("molinari-2022-honeycomb-trapezium-huckel-permanent"),
                    ResolutionKind.Proved))),
        []));

    private static Formula ClaimFormula()
    {
        Formula r = F.Id("R"), k = F.Id("k"), n = F.Id("n"), x = F.Id("x"), y = F.Id("y");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var weights = new Formula.TypeArrow(naturals, r);
        var huckel = Call("huckel", k, n, x, y);
        var identity = new Formula.Relation(Call("permanent", huckel), FormulaRelationOperator.Equal, Call("det", huckel));
        var body = All("k", naturals, All("n", naturals, All("x", weights, All("y", weights, identity))));
        return Disp(All("R", Name("Type"), new Formula.Logic(Call("CommRing", r), FormulaLogicOperator.Implies, body)));
    }

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Formula All(string v, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(v), type, body);
}
