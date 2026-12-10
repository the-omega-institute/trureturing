using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class ReflectionMemoryReturnsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026reflectionmemory");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflection memory and return observations",
        H("Reflection memory and return observations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("reflected-one-and-two-step-means"),
                DeclarationHandle.Create(Owner + ".reflected_means"),
                H("Matrix means under reflected signs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The fair one-step mean is the symmetric part S. When the two signs are fair, independent of the positive draws and have correlation c, the two-step mean is S squared plus c times D squared. The calculation holds without assuming S and D commute."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bell-return-difference"),
                DeclarationHandle.Create(Owner + ".bell_difference"),
                H("Bell return difference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For the fixed positive histogram and the three signed rotation blocks using the Bell projector, the one-to-two-step difference is (522973 − 2155 c)/400000000."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mean-real-ray-return-difference"),
                DeclarationHandle.Create(Owner + ".ray_mean_difference"),
                H("Averaged real-ray return difference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The uniform average over the twelve real rays gives the difference (1705 − 1819 c)/300000000."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-real-return-cancellation"),
                DeclarationHandle.Create(Owner + ".only_average_cancellation"),
                H("The only admissible average cancellation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("On the correlation interval from minus one to one, the Bell difference is positive. The ray average vanishes at 1705/1819, and each labelled ray keeps a nonzero difference throughout the interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("return-and-label-advantages-at-cancellation"),
                DeclarationHandle.Create(Owner + ".advantages_at_cancellation"),
                H("Exact witnesses at the average cancellation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("At the common ray-average return, the Bell gap, the first coordinate ray gap and the full-label decision advantage have the stated positive rational values."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("optimal-two-class-preparation-bit"),
                DeclarationHandle.Create(Owner + ".experiment_two_class_optimum"),
                H("A sufficient preparation bit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For equal depth priors and uniformly drawn preparations, the exact two-class decoder optimum reaches the full-label value precisely for the positive ray set {0, 2, 5, 6, 9, 10} or its complement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("optimal-full-preparation-label"),
                DeclarationHandle.Create(Owner + ".experiment_full_label_optimum"),
                H("The full-label decision optimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A decoder that sees the ray label and the binary return reaches success probability one half plus (590131 − 643 c)/1200000000 over the full correlation interval."))),
                DescribeRole.Theorem))));
}
