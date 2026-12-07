using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpectralBounds;

internal sealed class SchmidtTuraProblem82Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.";
    private const string TwoLevelTheorem =
        "D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/schmidttura2026thresholdinertia");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimal signatures for at least two positive distance eigenvalues at two, three and four levels.",
        H("Schmidt–Tura Problem 8.2"),
        Blocks(
            Describe.Lean(DescribeId.Create("signature-graph"),
                DeclarationHandle.Create(Prefix + "signatureGraph"), H("Graph of a signature"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Read the coordinates in the order t₁, s₁, …, tₕ, sₕ. The vertices of cell i are indexed by the natural numbers below the ith size. Distinct vertices are adjacent exactly when the larger of their zero-based cell indices is odd. This is the creation word with alternating isolated and dominating runs. With all sizes positive, the last run joins every earlier vertex, so every graph distance is finite."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("qualifying-signature"),
                DeclarationHandle.Create(Prefix + "Qualifies"), H("Qualifying signatures"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("All coordinates are strictly positive. The real shortest-path distance matrix has at least two strictly positive eigenvalues, counted with their multiplicities. Minimality uses the coordinatewise order on signatures."))),
                DescribeRole.Definition),
            Paragraph(Text("At two levels, the frozen theorem "), Ref(TwoLevelTheorem),
                Text(" characterizes qualification by domination of the fifteen patterns of Conjecture 8.3. "
                + "These patterns are all positive and pairwise incomparable in the coordinatewise order. "
                + "Every qualifying signature dominates a listed pattern, which itself qualifies by the reverse implication. "
                + "Thus a minimal qualifying signature equals that pattern. Conversely, if a qualifying signature lies below a listed pattern, it dominates another listed pattern. "
                + "Incomparability forces the two patterns to coincide, and antisymmetry forces equality with the intermediate signature. "
                + "The fifteen patterns are therefore exactly the minimal qualifying signatures at two levels.")),
            Describe.Lean(DescribeId.Create("three-level-minima"),
                DeclarationHandle.Create(Prefix + "threeLevelMinima"), H("Three-level list"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Read the first component of each entry of level3Generators as a six-coordinate signature. The second component supplies the integral congruence certificate."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-level-minima"),
                DeclarationHandle.Create(Prefix + "fourLevelMinima"), H("Four-level list"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Read the first component of each entry of level4Generators as an eight-coordinate signature. The second component supplies the integral congruence certificate."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("three-level-classification"),
                DeclarationHandle.Create(Prefix + "problem82_three_levels"), H("Three levels"),
                StatementSource.FromAuthor(Classification(D(6), D(4, 7))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("There are 47 entries in the list M. For any six-coordinate natural signature, minimality for the qualifying predicate is equivalent to membership in M. For any strictly positive signature, qualification is equivalent to dominating one of those entries. The checker verifies 26 boxes covering the complement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-level-classification"),
                DeclarationHandle.Create(Prefix + "problem82_four_levels"), H("Four levels"),
                StatementSource.FromAuthor(Classification(D(8), D(7, 6))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("There are 76 entries in the list M. For any eight-coordinate natural signature, minimality for the qualifying predicate is equivalent to membership in M. For any strictly positive signature, qualification is equivalent to dominating one of those entries. The checker verifies 46 boxes covering the complement."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("schmidt-tura-2026-problem-82"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Prefix + "problem82_three_levels"),
                     DeclarationHandle.Create(TwoLevelTheorem)])))));

    private static Formula Classification(Formula dimension, Formula count)
    {
        Formula x = StrataLint.Scribe.FormulaDsl.Id("x");
        Formula i = StrataLint.Scribe.FormulaDsl.Id("i");
        Formula row = StrataLint.Scribe.FormulaDsl.Id("r");
        Formula minima = StrataLint.Scribe.FormulaDsl.Id("M");
        Formula domain = Seq(Mathbb, Grp(StrataLint.Scribe.FormulaDsl.Id("N")), Caret, Grp(dimension));
        Formula member = Seq(x, Sp, InMacro, Sp, minima);
        Formula qualifies = Seq(Operatorname, Grp(StrataLint.Scribe.FormulaDsl.Id("MinimalQualifies")), Open, x, Close);
        Formula strictSizes = Seq(Forall, Sp, i, Comma, Sp, D(0), Lt, x, Underscore, Grp(i));
        Formula distance = Seq(StrataLint.Scribe.FormulaDsl.Id("D"), Open, StrataLint.Scribe.FormulaDsl.Id("G"), Underscore, Grp(x), Close);
        Formula positive = Seq(StrataLint.Scribe.FormulaDsl.Id("i"), Underscore, Grp(Plus), Open, distance, Close, Geq, Sp, D(2));
        Formula dominates = Seq(Exists, Sp, row, Sp, InMacro, Sp, minima, Comma, Sp, row, Leq, Sp, x);
        return Disp(Seq(
            Operatorname, Grp(StrataLint.Scribe.FormulaDsl.Id("length")), Open, minima, Close, Eq, count, Sp, Land, Sp,
            Open, Forall, Sp, x, Sp, InMacro, Sp, domain, Comma, Sp, qualifies, Iff, Sp, member, Close,
            Sp, Land, Sp,
            Open, Forall, Sp, x, Sp, InMacro, Sp, domain, Comma, Sp,
            Open, strictSizes, Close, Sp, Rightarrow, Sp,
            Open, positive, Sp, Iff, Sp, dominates, Close, Close));
    }
}
