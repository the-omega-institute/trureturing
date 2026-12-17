using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class SphericalFourthLowerTailDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/SphericalFourthLowerTail.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lower coordinate tail supports on the simplex",
        H("Lower coordinate tail supports on the simplex"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-energy"),
                DeclarationHandle.Create(Owner + "low_energy"),
                H("Minimum energy with uncounted coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "For a squared profile y on the unit simplex and dt < 1, let s contain j " +
                    "coordinates at most t. The sum of deviations yᵢ − t outside s is at least " +
                    "1 − dt > 0, so j < d. Cauchy–Schwarz on those deviations gives " +
                    "H ≥ jt² + (1 − jt)²/(d − j), where H = ∑ᵢ yᵢ². A strict inequality yᵢ < t " +
                    "at any coordinate in s makes the energy inequality strict."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-adjacent-support"),
                DeclarationHandle.Create(Owner + "low_adjacent_support"),
                H("Adjacent supports for the threshold count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "For dt < 1 and j + 1 < d, the line joining the adjacent knots " +
                    "(lowerEnergy d t j, d − j) and (lowerEnergy d t (j + 1), d − j − 1) " +
                    "lies below the count at the energy of every simplex profile. Choose the " +
                    "uncounted set to be yᵢ ≤ t for the strict event or yᵢ < t for the closed event. " +
                    "For the closed event the line is strict whenever that set is nonempty."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-capped-energy"),
                DeclarationHandle.Create(Owner + "capped_energy"),
                H("Maximum energy under a coordinate cap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "When 0 < t ≤ 1 and every coordinate is at most t, let K be the largest " +
                    "integer up to d with Kt ≤ 1. The energy is at most Kt² + (1 − Kt)², " +
                    "including when the residual 1 − Kt vanishes. The inequality is strict " +
                    "when every coordinate is below t. The proof adds one coordinate at a time " +
                    "and carries a full t into the packed mass whenever the residual reaches t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-strict-profile"),
                DeclarationHandle.Create(Owner + "low_strict_profile"),
                H("Exact low strict knots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "With j coordinates equal to t and all other coordinates equal to (1 − jt)/(d − j), the energy is lowerEnergy d t j and exactly d − j squares exceed t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-closed-profile"),
                DeclarationHandle.Create(Owner + "low_closed_profile"),
                H("Perturbed low closed knots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "Replacing the j uncounted coordinates by s < t changes the energy to lowerEnergy d s j and keeps the closed count at d − j. This also gives count one at the mean threshold when d > 1 and j = d − 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-packed-cap-profile"),
                DeclarationHandle.Create(Owner + "packed_cap_profile"),
                H("Packed capped profile"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "Above the mean threshold, K full copies of the cap and one residual coordinate fit in dimension d. Their energy is Kt² + (1 − Kt)² and each coordinate is at most t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-energy-eq-uniform-iff"),
                DeclarationHandle.Create(Owner + "energy_eq_uniform_iff"),
                H("Uniform moment identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "On the unit simplex, the difference between the energy and 1/d is the sum of squared deviations from 1/d. Its vanishing forces every coordinate to equal 1/d."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-energy-eq-one-iff"),
                DeclarationHandle.Create(Owner + "energy_eq_one_iff"),
                H("Axis moment identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "At energy one, each product yᵢ(1 − yᵢ) vanishes. The simplex constraint then puts all mass on one coordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-strict-cap-approximation"),
                DeclarationHandle.Create(Owner + "strict_cap_approximation"),
                H("Approaching a cap from below"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "A convex combination with a strictly capped simplex profile moves every coordinate below the cap. The energy tends to the original energy as the mixing weight tends to zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-adjacent-strict-orbits"),
                DeclarationHandle.Create(Owner + "low_adjacent_strict_orbits"),
                H("Attained low strict segments"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "Choose two consecutive low strict profiles and use the unique orbit mixing weight that gives the required fourth moment."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-adjacent-closed-orbits"),
                DeclarationHandle.Create(Owner + "low_adjacent_closed_orbits"),
                H("Exact-moment approximation of the low closed segments"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "Choose both profile parameters just below t and recompute the orbit mixing weight at the specified moment. The closed probability approaches the adjacent support value."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-final-strict-orbits"),
                DeclarationHandle.Create(Owner + "low_final_strict_orbits"),
                H("Final low strict segment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "The final strict knot and the axis both have count one, so their orbit mixtures preserve that count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-final-closed-orbits"),
                DeclarationHandle.Create(Owner + "low_final_closed_orbits"),
                H("Final low closed segment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "Above the last low knot, a count-one profile with energy below the prescribed moment can be mixed with the axis."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-mean-strict-orbits"),
                DeclarationHandle.Create(Owner + "mean_strict_orbits"),
                H("Strict probability at the mean threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "The uniform and axis orbits have strict counts zero and one. Their mixture gives the probability (c − 1/d)/(d(1 − 1/d))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-mean-closed-orbits"),
                DeclarationHandle.Create(Owner + "mean_closed_orbits"),
                H("Closed probability at the mean threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "For every nonuniform moment, the perturbed count-one profile and the axis realize closed probability 1/d."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-uniform-closed-orbit"),
                DeclarationHandle.Create(Owner + "uniform_closed_orbit"),
                H("Full closed probability on the uniform orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "At thresholds at most 1/d, every coordinate square of the uniform orbit meets the closed threshold."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-uniform-strict-orbit"),
                DeclarationHandle.Create(Owner + "uniform_strict_orbit"),
                H("Strict probability on the uniform orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "Every coordinate square on the uniform orbit is 1/d, so the strict probability is the indicator of t < 1/d."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-axis-closed-orbit"),
                DeclarationHandle.Create(Owner + "axis_closed_orbit"),
                H("Closed probability on the axis orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "At each positive threshold at most one, the axis profiles count one coordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-terminal-orbits"),
                DeclarationHandle.Create(Owner + "terminal_orbits"),
                H("Witnesses at threshold one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "Every feasible moment admits a strict zero probability. Below the axis moment, a nearly axial profile with all squares below one can be mixed with the uniform orbit to realize closed zero probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-high-strict-orbits"),
                DeclarationHandle.Create(Owner + "high_strict_orbits"),
                H("Attainment above the mean threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "The packed cap has strict count zero. Mix with the uniform orbit below packed energy and with the axis above packed energy."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-high-zero-closed-orbits"),
                DeclarationHandle.Create(Owner + "high_zero_closed_orbits"),
                H("Closed probability zero below packed energy"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "At a moment strictly below packed energy, a strictly capped profile with larger energy and the uniform profile give an exact orbit mixture."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-high-final-closed-orbits"),
                DeclarationHandle.Create(Owner + "high_final_closed_orbits"),
                H("Exact-moment approximation at or above packed energy"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "Mix strictly capped profiles approaching the packed profile with the axis. Adjust the weight to hold the moment fixed and approach the closed affine boundary."))),
                DescribeRole.Theorem))));
}
