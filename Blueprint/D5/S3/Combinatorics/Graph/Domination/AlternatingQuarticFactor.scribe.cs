using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class AlternatingQuarticFactorDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/cosmealvarezzenteno2026dominationgalois");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The domination polynomial of a connected graph on eight vertices has a monic "
            + "irreducible quartic factor over the rationals whose root action has image A₄.",
        H("An alternating quartic factor of a domination polynomial"),
        Blocks(Describe.Lean(
            DescribeId.Create("alternating-quartic-domination-factor"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Domination/AlternatingQuarticFactor."
                + "exists_connected_domination_quartic_alternating"),
            H("Realization on eight vertices"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "After Proposition 6.3, Cosme-Álvarez and Zenteno write, “Thus A₄ is the first "
                    + "even-order transitive group of degree at most four for which we do not know a "
                    + "realization by a domination polynomial.” In the statement, DomQ(G) "
                    + "is the integer domination polynomial with coefficients mapped to ℚ. "
                    + "Roots(p) is the set of roots in the splitting field of p, and "
                    + "GalAction(p) sends a splitting-field automorphism over ℚ to its "
                    + "permutation of those roots. The action is injective and its image "
                    + "is exactly the subgroup of even permutations.")),
                Paragraph(Text(
                    "Take the complete bipartite graph with parts {0, 1, 2, 3} and "
                    + "{4, 5, 6, 7}, and add edges 4–6 and 5–7. A dominating set either "
                    + "meets both parts, is the whole first part, or lies in the second part "
                    + "and hits both matched edges. Counting each class by subset size gives "
                    + "((1 + X)⁴ − 1)² + X⁴ + ((1 + X)² − 1)². Over ℚ this is the product "
                    + "of X⁴ + 2X³ + 2X² and p = X⁴ + 6X³ + 14X² + 16X + 10.")),
                Paragraph(Text(
                    "The polynomial p(X − 2) = X⁴ − 2X³ + 2X² + 2 is Eisenstein at 2. "
                    + "The three complementary pairings of four roots yield the resolvent "
                    + "X³ − 14X² + 56X − 56, which is Eisenstein at 7 and splits in the "
                    + "quartic splitting field. The product of differences of the three "
                    + "resolvent roots equals the quartic Vandermonde determinant, whose "
                    + "square is 56². The square-Vandermonde parity lemma in LevensPascalian "
                    + "makes the quartic root action even. The transitive quartic root "
                    + "action and restriction to the resolvent splitting field make the "
                    + "group order divisible by 4 and 3, so its faithful image is the "
                    + "whole alternating group of order 12.")),
                Paragraph(Text(
                    "The realization concerns the irreducible quartic factor p in the sense of "
                    + "Proposition 6.3. The witness has a domination polynomial of degree eight, "
                    + "and the theorem gives the action on the four roots of p."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("cosme-alvarez-zenteno-alternating-quartic-domination"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        Formula graph = F.Id("G");
        Formula polynomial = F.Id("p");
        Formula action = Call("GalAction", polynomial);
        Formula roots = Call("Roots", polynomial);
        Formula rational = Seq(Mathbb, Grp(F.Id("Q")));
        return Seq(
            Exists, Sp, Typed(graph, Call("SimpleGraph", Call("Fin", D(8)))), Sp,
            Typed(polynomial, Seq(rational, OpenBracket, F.Id("X"), CloseBracket)), Comma, Sp,
            Call("Connected", graph), Sp, Land, Sp,
            Call("Monic", polynomial), Sp, Land, Sp,
            new Formula.Relation(Call("natDegree", polynomial), FormulaRelationOperator.Equal, D(4)),
            Sp, Land, Sp, Call("Irreducible", polynomial), Sp, Land, Sp,
            new Formula.Relation(polynomial, FormulaRelationOperator.Divides, Call("DomQ", graph)),
            Sp, Land, Sp, Call("Injective", action), Sp, Land, Sp,
            new Formula.Relation(Call("range", action), FormulaRelationOperator.Equal,
                Call("AlternatingGroup", roots)));
    }

    private static Formula Typed(Formula value, Formula type) =>
        Seq(Open, value, Colon, Sp, type, Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
