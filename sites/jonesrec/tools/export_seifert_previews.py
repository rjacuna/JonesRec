"""Ray-trace stills for the Rolfsen table from its precomputed Seifert films."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

SITE = Path(__file__).resolve().parents[1]
TABLE = SITE / "dist/assets/table/index.js"
OUTPUT = SITE / "dist/assets/seifert"
SPECIAL_FILES = {"0_1": "unknot.bin", "10_136": "1_1_2_3_2_1_2_2_3_2_2.bin"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("films", type=Path, help="directory with the Rolfsen film .bin files")
    parser.add_argument("--tachyon", default="tachyon", help="Tachyon executable, or its path in SageMath")
    parser.add_argument("--viewer", type=Path, default=SITE.parents[2] / "SeifertSurface")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--overwrite", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    table = json.loads(TABLE.read_text().split("=", 1)[1].strip().removesuffix(";"))
    jobs = []
    for entry in table:
        knot = entry["id"]
        film = args.films / SPECIAL_FILES.get(knot, knot + ".bin")
        if not film.is_file():
            parser.error(f"missing film for {knot}: {film}")
        target = OUTPUT / (knot + ".webp")
        if args.overwrite or not target.exists():
            jobs.append((film, target))
    OUTPUT.mkdir(parents=True, exist_ok=True)

    def render(job):
        film, target = job
        with TemporaryDirectory(dir=OUTPUT) as directory:
            scene = Path(directory) / "scene.dat"
            image = scene.with_suffix(".png")
            webp = scene.with_suffix(".webp")
            subprocess.run(["node", args.viewer / "tools/tachyon-film.mjs", film, scene, "640"], check=True)
            subprocess.run([args.tachyon, scene, "-numthreads", "2", "-shadow_filter_off", "-format",
                            "PNG", "-o", image], check=True, stdout=subprocess.DEVNULL)
            subprocess.run(["cwebp", "-quiet", "-q", "93", image, "-o", webp], check=True)
            webp.replace(target)
        return target.stem

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for index, knot in enumerate(pool.map(render, jobs), 1):
            if index % 25 == 0 or index == len(jobs):
                print(f"{index}/{len(jobs)} rendered ({knot})", flush=True)


if __name__ == "__main__":
    main()
