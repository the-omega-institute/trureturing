using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.IntrinsicRandomness;

internal sealed class AllStateMICDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/IntrinsicRandomness/AllStateMIC.";

    private static DocumentBlock Node(string id, string name, string title, string text, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "State-adapted rank-one Fourier POVMs, exact uniform Born probabilities and cyclic block extraction.",
        H("All-state intrinsic randomness: actual weighted Fourier measurement core"),
        Blocks(
            Paragraph(Text("The accompanying exact proof answers Gutierrez Anco–Nemoz–Brown arXiv:2410.16447v2 Section 4.1 Question 1 by constructing a state-adapted extremal minimally informationally complete POVM in every finite dimension. This native module proves the actual complex-root Fourier measurement construction is rank-one, PSD and normalized, achieves uniform state-weighted probabilities, has a nonzero diagonal-block determinant, and splits into literal Fourier frequency blocks. The all-dimensional off-diagonal Vandermonde separation and determinant perturbation proof, extremality, and conditional entropy consequences remain in the independently reviewed written proof and exact replay, not yet fully formalized here.")),
            Node("state-adapted-weight", "weight", "State-adapted spectral weight", "The diagonal probability adaptation, defined for every finite spectral probability vector.", DescribeRole.Definition),
            Node("state-adapted-weight-matrix", "weightMatrix", "Actual diagonal Fourier block", "The matrix of the state-adapted weights.", DescribeRole.Definition),
            Node("weight-column-sum", "column_sum", "Column normalization", "Sum the state-adapted weights using the normalization of the probability vector.", DescribeRole.Theorem),
            Node("state-weighted-row-sum", "weighted_row_sum", "Uniform state-weighted row sums", "The adaptation cancels exactly against the actual probability vector.", DescribeRole.Theorem),
            Node("weight-positivity", "weight_positive", "Strict positivity of every weight", "All probability entries lie in the unit interval; small positive epsilon ensures positivity.", DescribeRole.Theorem),
            Node("weight-matrix-action", "mulVec_formula", "Exact action of the weight matrix", "Computes the action including the scalar sum and rank-one perturbation.", DescribeRole.Theorem),
            Node("weight-kernel-zero", "weight_kernel_zero", "Zero kernel of the actual weight block", "Column normalization first forces zero coordinate sum, then the matrix acts by nonzero epsilon.", DescribeRole.Theorem),
            Node("actual-cyclic-orthogonality", "cyclic_orthogonality", "Actual cyclic Fourier orthogonality", "Derives exact orthogonality from the primitive complex root, geometric sum and root-power injectivity.", DescribeRole.Theorem),
            Node("chirped-base-vector", "baseVector", "Chirped weighted amplitude", "The exact complex primitive-root chirp times the square root of the positive weight divided by dimension.", DescribeRole.Definition),
            Node("actual-effects", "effects", "Actual rank-one Fourier effects", "The literal complex outer products indexed by the two finite outcome coordinates.", DescribeRole.Definition),
            Node("effect-entry-factorization", "effects_entry", "Actual outer-product entry factorization", "Separates the exact base amplitude and the two Fourier characters.", DescribeRole.Theorem),
            Node("effect-positive-semidefinite", "effects_posSemidef", "Positive semidefinite effects", "The literal outer products are PSD by the pinned matrix theorem.", DescribeRole.Theorem),
            Node("actual-effect-diagonal", "effects_diagonal", "Actual effect diagonal", "The phase factors have unit modulus, and the amplitude square is the proper state-adapted weight.", DescribeRole.Theorem),
            Node("uniform-born-probability", "uniform_probability", "Every weighted Born probability is dimension inverse-square", "The actual diagonal density times the literal effect has exact trace equal to inverse dimension square.", DescribeRole.Theorem),
            Node("actual-povm-normalization", "effects_normalized", "Actual complete effects sum to identity", "Fourier orthogonality cancels every off-diagonal and the column sums fix every diagonal.", DescribeRole.Theorem),
            Node("weight-determinant-nonzero", "weight_det_ne_zero", "Nonzero actual diagonal-block determinant", "Kernel elimination gives matrix invertibility and nonzero determinant.", DescribeRole.Theorem),
            Node("actual-effect-rank-one", "effects_rank_one", "Exact rank one of every effect", "Outer-product rank bound and a strictly positive diagonal prove rank exactly one.", DescribeRole.Theorem),
            Node("uniform-rank-one-povm", "uniform_rank_one_povm", "Uniform rank-one state-adapted finite POVM", "For any finite spectral probability vector, including zero entries, the actual complex effects are rank-one PSD, complete, uniform in state-weighted trace and have a nonzero diagonal block determinant.", DescribeRole.Theorem),
            Node("cyclic-phase-ratio", "phaseRatio", "Cyclic phase ratio", "The ratio of the actual primitive-root Fourier phases, written using complex conjugation.", DescribeRole.Definition),
            Node("actual-fourier-block", "fourierBlock", "Fourier-extracted effect block", "The actual complex weighted sum of the effects at a fixed Fourier frequency.", DescribeRole.Definition),
            Node("actual-fourier-block-entry", "fourierBlock_entry", "Literal Fourier block entry and separation", "The actual Fourier weighted sum retains precisely entries with matching phase ratio; all other entries vanish exactly.", DescribeRole.Theorem)
        )));
}
