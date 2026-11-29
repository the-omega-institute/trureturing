using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Barbell;

internal sealed class DetourDistanceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Barbell/DetourDistance.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    public DocumentDefinition Create()
    {
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var d = F.Id("d");
        var L = F.Id("L");
        var orders = Call("maximalOrders", d, L);
        var minimum = Call("arithmeticNumber", d, L);
        var statement = Seq(Forall, Sp, Open, d, Colon, nat, Close, Comma, Sp,
            Forall, Sp, Open, L, Colon, nat, Close, Comma, Sp,
            Open, D(2), Sp, Leq, Sp, d, Sp, Land, Sp, D(1), Sp, Leq, Sp, L, Close,
            Sp, Implies, Sp, Call("IsLeast", orders, minimum));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The least order of an inclusion-maximal detour different-distance set in a barbell.",
            H("The Lower Detour Different-Distance Number of Barbells"),
            Blocks(Describe.Lean(DescribeId.Create("lower-detour-number"),
                DeclarationHandle.Create(Owner + "lower_detour_different_distance"),
                H("Least maximal order"), StatementSource.FromAuthor(Disp(statement)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "Problem 4.3 (page 13) asks “Determine ddD for lollipops, barbells and tadpoles, "
                        + "and both numbers for grids, sunlets, snakes and generalized Petersen graphs.” "
                        + "Here the D in ddD is a subscript. The theorem takes the barbells of Theorem 2.8 "
                        + "with clique order d+1 and bridge length L, which is one more than the number "
                        + "of interior bridge vertices.")),
                    Paragraph(DefinitionDsl.Text(
                        "Cuts bound the support of a native simple walk, and the consecutive bridge walk "
                        + "with full clique portions attains the bound. A detour different-distance set "
                        + "selects at most one vertex in each nonattachment class. Compression gives an "
                        + "odd-step bridge progression with two optional side labels, restricted by "
                        + "the endpoint exclusions and midpoint closure. Every admissible extension "
                        + "lifts while keeping the selected representatives. This identifies the "
                        + "two sets of maximal orders. The whole bridge supplies a candidate and "
                        + "the arithmetic minimum is attained.")),
                    Paragraph(DefinitionDsl.Text(
                        "To classify bridge sets with at least two points, shift their indices by one "
                        + "and apply the lollipop progression lemma with path length L+1 and auxiliary "
                        + "clique parameter L+2. The shift preserves cardinality and midpoint closure. "
                        + "Every shifted index is at most L+1, which rules out a mixed collision. "
                        + "Subtract one from the resulting start to recover the bridge progression."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alsinai-ahmed-barbell-lower-detour-number"),
                    ResolutionKind.Proved)))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
