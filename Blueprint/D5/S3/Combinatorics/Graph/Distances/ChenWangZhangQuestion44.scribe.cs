using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class ChenWangZhangQuestion44Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/chenwangzhang2016hyperwiener");

    private static Formula BoundFormula()
    {
        var n = Id("n");
        var r = Id("r");
        var square = new Formula.Power(r, Num(2));
        var cube = new Formula.Power(r, Num(3));
        var numerator = Subtract(
            Add(Subtract(
                Add(new Formula.Negate(Multiply(Num(2), cube)), Multiply(Multiply(Num(3), n), square)),
                Multiply(Num(3), square)), Multiply(Multiply(Num(3), n), r)), r);
        var denominator = Add(Subtract(cube, Multiply(Num(7), r)), Multiply(Num(6), n));
        return Equal(Call("B", n, r), new Formula.Fraction(numerator, denominator));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A 32-vertex tree refutes both printed bounds on the leaf-to-hyper-centroid ratio.",
        H("A counterexample to Chen–Wang–Zhang Question 4.4"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("chen-wang-zhang-local-hyper-wiener"),
                DeclarationHandle.Create(Owner + "localHyperWiener"),
                H("Local hyper-Wiener index"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "At vertex v, sum d(v,x)² + d(v,x) over all vertices x, using shortest-path distance."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chen-wang-zhang-hyper-centroid"),
                DeclarationHandle.Create(Owner + "IsHyperCentroid"),
                H("Hyper-centroid"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A hyper-centroid minimizes the local hyper-Wiener score over all vertices of the tree."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chen-wang-zhang-question-4-4-bound"),
                DeclarationHandle.Create(Owner + "printedBound"),
                H("The right-hand side of equation (7)"),
                StatementSource.FromAuthor(FormulaDsl.Disp(BoundFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Evaluate the quotient in the rationals, including the negative terms of the numerator."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chen-wang-zhang-question-4-4-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The upper bound allowing either printed parameter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Question 4.4 (MATCH 76, §4.2, p. 756, and arXiv:1702.05303v1, p. 9) asks "
                        + "whether every finite simple tree of order n ≥ 2, leaf w, and hyper-centroid v "
                        + "satisfy ww(w)/ww(v) ≤ B(n,r). It prints r = floor(√(2n)) − 1 for "
                        + "0 ≤ s ≤ k−4 and r = floor(√(2n)) for k−3 ≤ s ≤ 2k. "
                        + "It also proposes equality at the r-comet T(n,r).")),
                    Paragraph(Text(
                        "The Lean proposition keeps the same tree and vertex quantifiers and asks "
                        + "for some r among the two printed values for each pair (w,v). The branch-specific "
                        + "upper bound implies this more permissive assertion wherever a branch is prescribed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chen-wang-zhang-question-4-4-refuted"),
                DeclarationHandle.Create(Owner + "result"),
                H("Both printed bounds fail on the same tree"),
                StatementSource.FromAuthor(FormulaDsl.Disp(new Formula.Not(Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take the path 0–1–2–3–4–5 and join each vertex from 6 through 31 directly to 0. "
                        + "This is the comet T(32,6). The distance certificate gives connectivity, "
                        + "and the graph has 31 edges and a leaf at 5.")),
                    Paragraph(Text(
                        "Project the attached leaves to 0. For distinct vertices their distance is "
                        + "the difference in projected positions in absolute value, plus one for each "
                        + "endpoint off the path. The zero set, unit edge bound, and distance-decreasing "
                        + "step to each unequal target certify all shortest-path distances.")),
                    Paragraph(Text(
                        "The scores at 0 and 5 are 122 and 1162. The proof compares the score at 0 "
                        + "with the score at every vertex, so 0 is a hyper-centroid. At n = 32 the two "
                        + "values of r are 7 and 8, with positive denominators 486 and 648. "
                        + "The exact comparisons are 1162/122 = 581/61 > 28/3 = B(32,7) and "
                        + "581/61 > 79/9 = B(32,8).")),
                    Paragraph(Text(
                        "Using the earlier decomposition 4n = k²+s gives k = 11 and s = 7. "
                        + "The first printed guard holds at equality, so its literal bound is 28/3. "
                        + "The witness ratio exceeds 28/3, the larger of the two bounds."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chen-wang-zhang-2016-question-4-4-leaf-hyper-centroid"),
                    ResolutionKind.Refuted))),
        []));
}
