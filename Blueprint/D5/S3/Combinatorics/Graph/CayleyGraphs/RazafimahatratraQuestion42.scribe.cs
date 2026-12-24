using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class RazafimahatratraQuestion42Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/razafimahatratra2026nondiagonalizable");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The adjacency matrix of Razafimahatratra's PSL₂ Cayley digraph has zero as an eigenvalue in every odd characteristic.",
        H("The zero eigenvalue in Question 4.2"),
        Blocks(
            Definition("upperSL", "Upper triangular transvection",
                "For a field F and t in F, upperSL F t is the determinant-one matrix with rows (1,t) and (0,1)."),
            Definition("upper", "Projective class of the transvection",
                "The element upper F t is the image of upperSL F t in the quotient of SL₂(F) by its center. "
                + "Section 2 takes h = upper F 1."),
            Definition("connection", "Three connection families",
                "For an element h of a group G, connection h is the subset of G × G consisting of "
                + "(x,x⁻¹), (x,x²), and ((x²)⁻¹,x⁻¹) for each x conjugate to h. "
                + "These are the diagonal conjugation orbit of (h,h⁻¹) and its two images under "
                + "ψ(g,k) = (k⁻¹,k⁻¹g). Membership is a disjunction of three equalities, so repeated pairs contribute once."),
            Definition("generators", "The source connection set",
                "The set generators F is connection (upper F 1) in PSL₂(F) × PSL₂(F). "
                + "In characteristic three, x³ = 1 for every conjugate x of h, so all three pair expressions coincide."),
            Definition("arc", "Arc orientation",
                "There is an arc from u to v precisely when v u⁻¹ belongs to the connection set."),
            Definition("adjacencyMatrix", "Complex adjacency matrix",
                "Rows are sources u and columns are targets v. The entry at (u,v) is 1 when arc C u v "
                + "holds and 0 otherwise. Matrix multiplication on a column f is the outgoing sum of f(cu) over c in C."),
            Describe.Lean(DescribeId.Create("razafimahatratra-question42-result"),
                DeclarationHandle.Create(Prefix + "result"), H("Zero is an eigenvalue"),
                StatementSource.FromAuthor(Disp(Result())), AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The first clause of Question 4.2 asks whether zero is an eigenvalue "
                        + "provided that the digraph is non-diagonalizable. The conclusion holds for every "
                        + "finite field F with Odd (ringChar F), including both odd residue classes of |F| modulo four. "
                        + "Matrix.mulVec uses Fintype.ofFinite on the vertex pair type. The theorem supplies a "
                        + "nonzero complex column f with product zero.")),
                    Paragraph(Text("PSL₂(F) acts doubly transitively on the projective line. "
                        + "The connection set is stable under simultaneous conjugation. Its first components "
                        + "are conjugate to the upper triangular transvections with parameter 1 or −2, "
                        + "each fixing exactly the line spanned by (1,0). Odd characteristic ensures −2 is nonzero. "
                        + "The fixed-point count theorem supplies a nonzero vector annihilated by outgoing adjacency, "
                        + "and summing by the change of variables v = cu identifies that operator with Matrix.mulVec."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("razafimahatratra-2026-question-42-zero-eigenvalue"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create("razafimahatratra-question42-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Inst(Formula type) => Seq(OpenBracket, type, CloseBracket, Sp);

    private static Formula Result()
    {
        var field = F.Id("F");
        var vector = F.Id("f");
        var group = Call("PSL", D(2), field);
        var vertices = Seq(group, Sp, Times, Sp, group);
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var matrix = Call("adjacencyMatrix", Call("generators", field));
        var kernel = Seq(vector, Sp, Neq, Sp, D(0), Sp, Land, Sp,
            Call("mulVec", matrix, vector), Sp, Eq, Sp, D(0));
        var witness = new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create("f"), new Formula.TypeArrow(vertices, complex), kernel);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("F"),
            F.Id("Type"), Seq(Inst(Call("Field", field)), Inst(Call("Finite", field)),
                Call("Odd", Call("ringChar", field)), Sp, Rightarrow, Sp, witness));
    }
}
