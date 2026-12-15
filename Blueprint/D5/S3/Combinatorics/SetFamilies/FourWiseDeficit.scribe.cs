using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamilies;

internal sealed class FourWiseDeficitDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/SetFamilies/FourWiseDeficit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict degree bound for a covering four-wise union downset with triple deficit two.",
        H("The two-point triple-deficit case"), Blocks(
            Paragraph(Text(
                "The ground set is Fin n. A family consists of distinct subsets and degree counts "
                + "its members containing a given point. Covering means every point belongs to at "
                + "least one member. Downward closure means every subset of a member lies in the "
                + "family. UnionDeficit(F,r,d) means that the union of any r members has at least d "
                + "points missing, allowing repeated choices.")),
            Describe.Lean(DescribeId.Create("four-wise-deficit-strict-degree"),
                DeclarationHandle.Create(Gid + ".strict_minimum_degree"),
                H("Strict minimum degree bound"),
                StatementSource.FromAuthor(F.Disp(Statement())),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create(
                    "D5/L/Combinatorics/franklwang2026fourwiseunion")),
                Blocks(
                    Paragraph(Text(
                        "Choose a triple whose union misses two points. Downward closure lets us make "
                        + "its three members disjoint without changing their union. Together with those "
                        + "three members, any member containing both omitted points would cover the ground "
                        + "set. Thus the two links are families on the three blocks.")),
                    Paragraph(Text(
                        "For each block the two trace families cannot produce a covering pair. The "
                        + "relative complements of the first trace family and the second trace family "
                        + "are disjoint. Their sizes add to at most the size of the block powerset. "
                        + "Each link injects into its trace tuples.")),
                    Paragraph(Text(
                        "If both degrees reach the threshold, both trace injections are surjective and "
                        + "each complement count attains equality. The relative complement of every "
                        + "missing trace then lies in the other family. Extend a maximal trace by one "
                        + "point to produce a pair of traces missing exactly that point. Surjectivity "
                        + "combines the block witnesses into a pair of original members missing at most "
                        + "three points. This contradicts the two-member deficit of at least four."))),
                DescribeRole.Theorem)), []));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var family = F.Id("F");
        var x = F.Id("x");
        var result = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            Call("Fin", n), F.Seq(new Formula.Number(32), F.Sp, F.Cdot, F.Sp, Call("degree", family, x),
                F.Sp, F.Lt, F.Sp, new Formula.Power(F.D(2), n)));
        var conditions = F.Seq(
            Call("covering", family), F.Sp, F.Land, F.Sp,
            Call("downset", family), F.Sp, F.Land, F.Sp,
            Call("unionDeficit", family, F.D(4), F.D(1)), F.Sp, F.Land, F.Sp,
            Call("unionDeficit", family, F.D(3), F.D(2)), F.Sp, F.Land, F.Sp,
            Call("Not", Call("unionDeficit", family, F.D(3), F.D(3))), F.Sp, F.Land, F.Sp,
            Call("unionDeficit", family, F.D(2), F.D(4)));
        var implication = F.Seq(F.Open, conditions, F.Close, F.Sp, F.Implies, F.Sp, result);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), F.Id("Nat"),
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("F"),
                Call("Family", n), implication));
    }

    private static Formula Call(string name, params Formula[] values) =>
        new Formula.Apply(F.Id(name), [.. values]);
}
