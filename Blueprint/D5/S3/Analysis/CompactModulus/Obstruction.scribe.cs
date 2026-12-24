using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.CompactModulus;

internal sealed class CompactModulusObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/CompactModulus/Obstruction";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/kasyanov2026compactmoduli");

    private static readonly LibraryNoteRef Paul = LibraryNoteRef.Create("D5/L/Analysis/paul1989weakcompactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive weakly continuous scalar series gives a rank-one counterexample.",
        H("A triangular obstruction to compact moduli"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weaktostrong"),
                DeclarationHandle.Create(Module + ".WeakToStrong"),
                H("Weak-to-strong continuity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The operator sends every weakly convergent sequence to a sequence converging in the norm of the dual to the image of the weak limit."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("iscompactseminorm"),
                DeclarationHandle.Create(Module + ".IsCompactSeminorm"),
                H("Compact seminorm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("A seminorm bounded by a nonnegative multiple of the norm is compact when every norm-bounded sequence has a subsequence that is Cauchy in the seminorm."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ismodulus"),
                DeclarationHandle.Create(Module + ".IsModulus"),
                H("Modulus of continuity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("A modulus is finite, nonnegative and nondecreasing, vanishes at zero, and has right limit zero there."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dualseminorm"),
                DeclarationHandle.Create(Module + ".dualSeminorm"),
                H("Extended dual seminorm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Take the supremum of the evaluations of the functional on the seminorm unit ball. Zero belongs to the ball, so this supremum also equals the supremum of the nonnegative parts of those evaluations."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hascompactmodulus"),
                DeclarationHandle.Create(Module + ".HasCompactModulus"),
                H("Compact modulus of continuity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Use one compact seminorm on the space. For each positive radius, the associated modulus evaluated at the seminorm of the input difference bounds the extended dual seminorm of the output difference for every pair in the closed ball."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dualseminorm-le-iff"),
                DeclarationHandle.Create(Module + ".dualSeminorm_le_iff"),
                H("Pointwise form of the dual estimate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A finite extended dual bound is equivalent to bounding the absolute value of every evaluation by that bound times the seminorm. For continuous seminorms the forward bound is Kasyanov’s Lemma 2.4(a). The Lean finite-cap equivalence works for arbitrary seminorms. For the forward implication, use both signs of the test vector. Divide the vector by its seminorm plus a positive number and then let the added number tend to zero. This also proves the estimate on the kernel of the seminorm. The converse follows by taking the supremum on the unit ball."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weakdenominator"),
                DeclarationHandle.Create(Module + ".weakDenominator"),
                H("The scalar denominator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Add the absolute value of the detecting functional to a geometric series of clipped ramps. The ramp is min(1, max(0, 2t/δ − 1)), and the summand at j is the complement of this ramp evaluated at the jth functional, weighted by 2 to the power −(j+1)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rankone"),
                DeclarationHandle.Create(Module + ".rankOne"),
                H("The rank-one operator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Multiply the first functional, normalized to have value one on the first test vector, by the reciprocal of the denominator minus one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hasunitballestimate"),
                DeclarationHandle.Create(Module + ".HasUnitBallEstimate"),
                H("The estimate on the closed unit ball"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("On the closed unit ball, retain the norm bound on the seminorm, the finite nonnegative nondecreasing bound and the extended dual estimate."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("triangular-obstruction"),
                DeclarationHandle.Create(Module + ".triangular_obstruction"),
                H("Triangular pairings violate the unit-ball estimate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source, Paul),
                Blocks(
                    Paragraph(Text("On each test vector the detecting functional vanishes, the first m+1 coordinates are at least δ, and every later coordinate is zero. Every point where the detecting functional vanishes has a coordinate below δ. The denominator is therefore everywhere positive, is one at zero, and equals 2 to the power −(m+1) on test vector m.")),
                    Paragraph(Text("Paúl’s Proposition on page 457 uses the reciprocal of a uniformly convergent series of nonnegative weakly continuous functions. Here geometric majorization gives uniform convergence. Each summand is continuous for the weak topology, so the reciprocal and the resulting operator are weakly continuous into the dual norm topology. The operator is zero at zero, and evaluation of its value on test vector m against the first test vector gives 2 to the power m+1 minus one.")),
                    Paragraph(Text("The norm bound on the seminorm and monotonicity of the modulus would bound that evaluation by a fixed multiple of the seminorm of the first test vector. The computed evaluations diverge, which refutes the estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("universalcompactmodulus"),
                DeclarationHandle.Create(Module + ".UniversalCompactModulus"),
                H("The universal compact-modulus property"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Every sequentially weak-to-norm continuous map into the continuous dual has a compact modulus in the sense of Definition 2.9."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("not-universal-of-no-unit-ball-estimate"),
                DeclarationHandle.Create(Module + ".not_universal_of_no_unit_ball_estimate"),
                H("Failure of the universal property"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A weak-to-strong operator violating the radius-one estimate refutes the universal property, since every compact modulus supplies that estimate."))),
                DescribeRole.Theorem))));
}
