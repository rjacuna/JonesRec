"""Hysteretic admission for independent fusion groups, not worker restarts."""
from dataclasses import dataclass

GIB=2**30

@dataclass
class FusionAdmission:
    maximum: int
    reserve: int
    per_worker: int = 3*GIB//4
    current: int = 0

    def __post_init__(self):
        if self.maximum<1 or self.reserve<0 or self.per_worker<=0:
            raise ValueError('invalid fusion memory policy')

    def update(self,available):
        # First admission budgets the estimated incremental cost of every worker.
        if not self.current:
            self.current=max(1,min(self.maximum,(available-self.reserve)//self.per_worker))
        else:
            # Already active/warm workers are reflected in available memory.
            # Drain before reducing concurrency; use distinct up/down thresholds.
            while self.current>1 and available<self.reserve+(self.current-1)*self.per_worker//2:
                self.current-=1
            while self.current<self.maximum and available>=self.reserve+(self.current+1)*self.per_worker+self.per_worker//3:
                self.current+=1
        return self.current
