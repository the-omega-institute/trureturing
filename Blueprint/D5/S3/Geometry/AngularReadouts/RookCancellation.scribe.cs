using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class RookCancellationDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef PartialPermanentSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/briquelkoiran2009dichotomy");

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula At(Formula symbol, params Formula[] arguments) =>
        new Formula.Apply(symbol, [.. arguments]);
    private static Formula Indexed(string name, Formula index) =>
        Seq(F.Id(name), Underscore, Grp(index));
    private static Formula Binder(Formula variable, Formula type) =>
        Seq(Open, variable, Colon, Sp, type, Close);

    private static Formula CancellationStatement()
    {
        var universe = F.Id("u");
        var n = F.Id("n");
        var ring = F.Id("R");
        var matrix = F.Id("A");
        var matching = F.Id("f");
        var bits = F.Id("b");
        var index = At(Op("Fin"), n);
        var matrixType = At(Op("Matrix"), index, index, ring);
        var partial = At(Op("Partial"), n);
        var missing = At(Op("Missing"), matching);
        var markerType = Seq(missing, Sp, To, Sp, Op("Bool"));
        return Disp(new Formula.Aligned([
            Seq(Amp, Forall, Sp, Binder(universe, Op("Universe")), Thin,
                Binder(n, Seq(Mathbb, Grp(F.Id("N")))), Thin,
                Binder(ring, Seq(Op("Type"), Underscore, Grp(universe))), Thin,
                OpenBracket, At(Op("CommRing"), ring), CloseBracket, Thin,
                Binder(matrix, matrixType), Comma),
            Seq(Amp, Quad, Sum, Underscore, Grp(matching, Colon, Sp, partial), Sp,
                At(Indexed("w", matrix), matching), Sp, Cdot, Sp,
                Left, Open, Sum, Underscore, Grp(bits, Colon, Sp, markerType), Sp,
                At(Indexed("s", ring), matching, bits), Right, Close, Sp, Eq, Sp,
                At(Op("per"), matrix))
        ]));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How can a sum over partial assignments of rows to columns retain exactly the permutation terms?",
        H("Cancelling incomplete matchings with private row signs"),
        Blocks(Describe.Lean(DescribeId.Create("private-row-signs"),
            DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/RookCancellation.cancellation"),
            H("The signed sum over partial injections equals the permanent"),
            StatementSource.FromAuthor(CancellationStatement()),
            AssessedProvenance.FromRepo(PartialPermanentSource), Blocks(
                Paragraph(Text("The universe level u is arbitrary. Fin(n) consists of the indices from 0 to n−1 and indexes both rows and columns of A. Partial(n) consists of maps from Fin(n) to Option(Fin(n)) whose assigned columns are distinct. A row maps to none or to some(j) for its chosen column j. Missing(f) consists exactly of the rows mapped to none.")),
                Paragraph(Text("The weight w_A(f) is the product in R over all rows i, using A(i,j) when row i is assigned to column j and 1 when it is unassigned. For each Boolean function b on Missing(f), the sign s_R(f,b) is the product in R over those missing rows i, with factor −1 if b(i) is true and 1 if it is false. On the right, per(A) sums over all permutations σ of Fin(n), with the product of A(σ(j),j) over columns j for each σ.")),
                Paragraph(Text("For fixed f, the independent Boolean choices contribute a factor 1+(−1)=0 for each missing row. When every row is assigned, the unique function on the empty set contributes the empty product 1. A total injection on Fin(n) is bijective. Writing it as the inverse of σ gives exactly the column-indexed product in the permanent. This includes n=0, with one empty bijection of weight 1.")),
                Paragraph(Text("Briquel and Koiran define the partial permanent and cite the projection that Bürgisser credits to Jerrum, using private edges of weight −1 on both sides of the bipartite graph. The identity here is the repository's row-only adaptation over arbitrary commutative rings. In the three-literal CNF witness construction, each row has one private Boolean marker that can be true only when the row is unassigned. Substituting −1 for every marker realizes the inner sign sum."))),
            DescribeRole.Theorem))));
}
