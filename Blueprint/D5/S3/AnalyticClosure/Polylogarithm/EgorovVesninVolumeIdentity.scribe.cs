using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.AnalyticClosure.Polylogarithm;

internal sealed class EgorovVesninVolumeIdentityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/AnalyticClosure/Polylogarithm/EgorovVesninVolumeIdentity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Lobachevsky identity for Egorov–Vesnin Question 6.4.",
        H("Exact Lobachevsky identity for Egorov–Vesnin Question 6.4"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("theta"),
                DeclarationHandle.Create(Module + ".theta"),
                H("Löbell angle"),
                StatementSource.FromAuthor(Disp(Seq(Named("theta"), Sp, Eq, Sp, Pi, Sp, Slash, Sp, D(2), Sp, Minus, Sp, Named("arccos"), Sp, Open, Sp, D(1), Sp, Slash, Sp, Named("sqrt"), Sp, Open, Sp, D(3), Sp, Close, Sp, Close))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/egorovvesnin2026normalizedvolumes")),
                Blocks(Paragraph(DefinitionDsl.Text("This is the angle theta six in equation (12) of Egorov and Vesnin."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phi"),
                DeclarationHandle.Create(Module + ".phi"),
                H("Cuboctahedral angle"),
                StatementSource.FromAuthor(Disp(Seq(Named("phi"), Sp, Eq, Sp, Named("arctan"), Sp, Open, Sp, Named("sqrt"), Sp, Open, Sp, D(2), Sp, Close, Sp, Close))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/egorovvesnin2026normalizedvolumes")),
                Blocks(Paragraph(DefinitionDsl.Text("This is the parameter phi in equation (13), which complements theta."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("equation12left"),
                DeclarationHandle.Create(Module + ".equation12Left"),
                H("Löbell volume expression"),
                StatementSource.FromAuthor(Disp(Seq(Named("equationLeftTwelve"), Sp, Eq, Sp, D(3), Sp, Cdot, Sp, Open, Sp, D(2), Sp, Cdot, Sp, Named("lobachevsky"), Sp, Open, Sp, Named("theta"), Sp, Close, Sp, Plus, Sp, Named("lobachevsky"), Sp, Open, Sp, Named("theta"), Sp, Plus, Sp, Pi, Sp, Slash, Sp, D(6), Sp, Close, Sp, Plus, Sp, Named("lobachevsky"), Sp, Open, Sp, Named("theta"), Sp, Minus, Sp, Pi, Sp, Slash, Sp, D(6), Sp, Close, Sp, Plus, Sp, Named("lobachevsky"), Sp, Open, Sp, Pi, Sp, Slash, Sp, D(2), Sp, Minus, Sp, D(2), Sp, Cdot, Sp, Named("theta"), Sp, Close, Sp, Close))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/egorovvesnin2026normalizedvolumes")),
                Blocks(Paragraph(DefinitionDsl.Text("Equation (12) gives this expression for the volume of the compact right-angled Löbell polyhedron L(6)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("equation13left"),
                DeclarationHandle.Create(Module + ".equation13Left"),
                H("Cuboctahedral half volume expression"),
                StatementSource.FromAuthor(Disp(Seq(Named("equationLeftThirteen"), Sp, Eq, Sp, D(4), Sp, Cdot, Sp, Named("lobachevsky"), Sp, Open, Sp, Pi, Sp, Slash, Sp, D(2), Sp, Minus, Sp, Named("phi"), Sp, Close, Sp, Plus, Sp, D(8), Sp, Cdot, Sp, Named("lobachevsky"), Sp, Open, Sp, Named("phi"), Sp, Close, Sp, Minus, Sp, D(3), Sp, Cdot, Sp, Named("lobachevsky"), Sp, Open, Sp, D(2), Sp, Cdot, Sp, Named("phi"), Sp, Close, Sp, Plus, Sp, Named("lobachevsky"), Sp, Open, Sp, D(4), Sp, Cdot, Sp, Named("phi"), Sp, Close, Sp, Slash, Sp, D(2)))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/egorovvesnin2026normalizedvolumes")),
                Blocks(Paragraph(DefinitionDsl.Text("The left-hand side of equation (13) is half the volume of the ideal regular cuboctahedron given by Adams and coauthors in Lemma 5.5."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("antiprismexpression"),
                DeclarationHandle.Create(Module + ".antiprismExpression"),
                H("Antiprism volume expression"),
                StatementSource.FromAuthor(Disp(Seq(Named("antiprismExpression"), Sp, Eq, Sp, D(8), Sp, Cdot, Sp, Named("lobachevsky"), Sp, Open, Sp, D(3), Sp, Cdot, Sp, Pi, Sp, Slash, Sp, D(8), Sp, Close, Sp, Plus, Sp, D(8), Sp, Cdot, Sp, Named("lobachevsky"), Sp, Open, Sp, Pi, Sp, Slash, Sp, D(8), Sp, Close))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/egorovvesnin2026normalizedvolumes")),
                Blocks(Paragraph(DefinitionDsl.Text("The shared right side of equations (12) and (13) is the volume of the ideal right-angled quadrilateral antiprism."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("equation12left-eq-equation13left"),
                DeclarationHandle.Create(Module + ".equation12Left_eq_equation13Left"),
                H("Equality of the analytic expressions"),
                StatementSource.FromAuthor(Disp(Seq(Named("equationLeftTwelve"), Sp, Eq, Sp, Named("equationLeftThirteen")))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Analysis/egorovvesnin2026normalizedvolumes")),
                Blocks(Paragraph(DefinitionDsl.Text("Three five-term substitutions in the quadratic field generated by the square root of minus two give a four-value Lobachevsky relation. Duplication and triplication then establish equality of these two explicit real integrals. Equation (13), supplied by the published geometric formulas, gives equation (12) by transitivity. The volume interpretation uses the two literature volume formulas and the cuboctahedral split into two isometric antiprisms. In the Klein model the ideal cuboctahedron has vertices at the permutations of (plus or minus c, plus or minus c, zero), with c the reciprocal square root of two. Reflection in the equatorial plane interchanges its halves. Each half has two ideal quadrilateral faces and eight triangular faces, with right angles along the cut and inherited edges. Realization uniqueness and volume additivity give the factor of two."))),
                DescribeRole.Theorem))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
}
