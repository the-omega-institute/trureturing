using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class ProjectedKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The projected source probability sums each raw cover separately. The weighted labelled kernel supplies the reversal, harmonic identity and connectivity required for the stationary law.", H("ProjectedKernel"), Blocks(
            Paragraph(Text("The projected source probability sums each raw cover separately. The weighted labelled kernel supplies the reversal, harmonic identity and connectivity required for the stationary law.")),
            Describe.Lean(DescribeId.Create("projectedkernel-sourcetransition"),
                DeclarationHandle.Create(Module + ".sourceTransition"), H("sourceTransition"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def sourceTransition (m μ : Reduced k) : ℚ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projectedkernel-columnweight"),
                DeclarationHandle.Create(Module + ".columnWeight"), H("columnWeight"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("def columnWeight (m : Reduced k) (i : Fin k) : ℚ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projectedkernel-columnkernel"),
                DeclarationHandle.Create(Module + ".columnKernel"), H("columnKernel"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("noncomputable def columnKernel (m μ : Reduced k) : ℚ"))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projectedkernel-sourcetransition-eq-doob"),
                DeclarationHandle.Create(Module + ".sourceTransition_eq_doob"), H("sourceTransition_eq_doob"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sourceTransition_eq_doob (m μ : Reduced k) (rectangleProduct : ∀ (n : Reduced k) (i : Fin k), sourceCoefficient (fun j => liftReduced n j + rectangle i j) = sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i)) : sourceTransition m μ = doob columnKernel (sourceCoefficient ∘ liftReduced) m μ"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("projectedkernel-columnkernel-harmonic"),
                DeclarationHandle.Create(Module + ".columnKernel_harmonic"), H("columnKernel_harmonic"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem columnKernel_harmonic (m : Reduced k) (rectangleProduct : ∀ (n : Reduced k) (i : Fin k), sourceCoefficient (fun j => liftReduced n j + rectangle i j) = sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i)) (pieri : ∑ i ∈ weakCoverColumns (liftReduced m), sourceCoefficient (rawColumnTarget (liftReduced m) i) = sourceCoefficient (liftReduced m)) : (∑ μ, columnKernel m μ * sourceCoefficient (liftReduced μ)) = sourceCoefficient (liftReduced m)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("projectedkernel-columnkernel-eq-labelledkernel"),
                DeclarationHandle.Create(Module + ".columnKernel_eq_labelledKernel"), H("columnKernel_eq_labelledKernel"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem columnKernel_eq_labelledKernel (m μ : Reduced k) : columnKernel m μ = labelledKernel rectangleLabelWeight (reducedCycle m) (reducedCycle μ)"))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("projectedkernel-sourcetransition-connected"),
                DeclarationHandle.Create(Module + ".sourceTransition_connected"), H("sourceTransition_connected"),
                StatementSource.WithoutFormula(), Provenance, Blocks(Paragraph(Text("theorem sourceTransition_connected (rectangleProduct : ∀ (n : Reduced k) (i : Fin k), sourceCoefficient (fun j => liftReduced n j + rectangle i j) = sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i)) (positive : ∀ m : Reduced k, 0 < sourceCoefficient (liftReduced m)) (rectanglePositive : ∀ i : Fin k, 0 < sourceCoefficient (rectangle i)) (m μ : Reduced k) : Relation.ReflTransGen (fun a b => 0 < sourceTransition a b) m μ"))), DescribeRole.Theorem)), []));
}
